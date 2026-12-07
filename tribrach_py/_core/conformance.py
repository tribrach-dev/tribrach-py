"""Reference implementation of the instrument conformance cases in
tests/conformance. Instruments must produce the same results in their own
language; this file shows the cases agree with each other and with the
schemas. Run: python tools/conformance.py"""

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CASES = ROOT / "tests" / "conformance"
STAMP = re.compile(r"^[0-9a-f]{16}$")
PREFIX = "tribrach:"


def split_args(text):
    """Split on runs of spaces/tabs, keeping «...» groups whole."""
    args, cur, quoted = [], "", False
    for ch in text:
        if ch == "«":
            quoted = True
        elif ch == "»":
            quoted = False
        if ch in " \t" and not quoted:
            if cur:
                args.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        args.append(cur)
    return args


def parse_annotation(line):
    """One comment line (with its // marker) -> directive dict, error dict or None."""
    if not line.startswith("//"):
        return None
    body = line[2:]
    if not body.startswith(PREFIX):
        return None
    words = split_args(body[len(PREFIX):].rstrip())
    name, args = (words[0], words[1:]) if words and not body[len(PREFIX):].startswith((" ", "\t")) else ("", words)
    arity = {"link": 1, "stamp": 1, "pure": 0, "step": 1, "guard": 1, "exempt": 1}
    if name not in arity:
        return {"error": "unknown-directive"}
    if len(args) < arity[name]:
        return {"error": "missing-argument"}
    if len(args) > arity[name]:
        return {"error": "extra-argument"}
    if name in ("link", "guard", "exempt"):
        return {"directive": name, "lean": args[0]}
    if name == "stamp":
        if not STAMP.match(args[0]):
            return {"error": "bad-stamp"}
        return {"directive": "stamp", "stamp": args[0]}
    if name == "step":
        if args[0] not in ("lock", "read", "write", "unlock"):
            return {"error": "bad-step"}
        return {"directive": "step", "step": args[0]}
    return {"directive": "pure"}


def reaches(by, calls):
    """The Lean names linked by functions reachable through static calls."""
    seen, todo, out = set(), list(calls), set()
    while todo:
        n = todo.pop()
        if n in seen or n not in by:
            continue
        seen.add(n)
        out |= set(by[n].get("links", []))
        todo += by[n].get("calls", [])
    return out


def guards(functions):
    """One rule, every path (guards.json): callers of a guarded source must call the linked predicate."""
    by = {f["name"]: f for f in functions}
    linked = {x for f in functions for x in f.get("links", [])}
    out = []
    for x in sorted({x for f in functions for x in f.get("guards", [])} - linked):
        out.append({"code": "no-predicate", "lean": x})
    for c in functions:
        calls = c.get("calls", [])
        calls_pred = reaches(by, calls)
        ok = set(c.get("links", [])) | set(c.get("guards", [])) | set(c.get("exempt", [])) | calls_pred
        for n in calls:
            for x in by.get(n, {}).get("guards", []):
                if x not in ok:
                    out.append({"code": "unguarded", "caller": c["name"], "source": n, "lean": x})
        guarded_called = {x for n in calls for x in by.get(n, {}).get("guards", [])}
        for x in c.get("exempt", []):
            if x not in guarded_called:
                out.append({"code": "exempt-unused", "caller": c["name"], "lean": x})
    key = lambda f: (f["code"], f.get("caller", ""), f.get("source", ""), f["lean"])
    return sorted({tuple(sorted(f.items())): f for f in out}.values(), key=key)


def calls_findings(doc):
    """One rule, every path, read from a tribrach.calls.v1 call graph (calls.json).
    Annotation text is the comment after its // or # marker; the guard findings
    are guards.json's over function ids, plus duplicate-id, bad-annotation,
    not-followed (an unguarded caller with calls the extractor couldn't resolve)
    and unbound-public (a public function, in a file holding a link, that is
    neither linked nor exempt from a rule linked there)."""
    out, functions, seen = [], [], set()
    for f in doc["functions"]:
        if f["id"] in seen:
            out.append({"code": "duplicate-id", "function": f["id"]})
            continue
        seen.add(f["id"])
        g = {"name": f["id"], "calls": f.get("calls", [])}
        for a in f.get("annotations", []):
            d = parse_annotation("//" + a["text"])
            if d is None:
                continue
            if "error" in d:
                out.append({"code": "bad-annotation", "function": f["id"], "text": a["text"], "error": d["error"]})
            elif d["directive"] in ("link", "guard", "exempt"):
                g.setdefault(d["directive"] + ("s" if d["directive"] != "exempt" else ""), []).append(d["lean"])
        functions.append(g)
    found = guards(functions)
    # Public surface: in a file holding a linked function, every public function
    # is linked itself or exempt from a rule linked in that file. An exemption
    # that answers this check is used, so its exempt-unused finding is dropped.
    linked_in = {}
    for f in doc["functions"]:
        g = next((x for x in functions if x["name"] == f["id"]), None)
        if g is not None:
            linked_in.setdefault(f["file"], set()).update(g.get("links", []))
    surface_exempt = set()
    for f in doc["functions"]:
        g = next((x for x in functions if x["name"] == f["id"]), None)
        rules = linked_in.get(f["file"], set())
        if g is None or not f.get("public") or not rules or g.get("links"):
            continue
        used = set(g.get("exempt", [])) & rules
        if used:
            surface_exempt |= {(f["id"], x) for x in used}
        else:
            out.append({"code": "unbound-public", "function": f["id"], "file": f["file"]})
    found = [x for x in found if not (x["code"] == "exempt-unused" and (x["caller"], x["lean"]) in surface_exempt)]
    unresolved = {}
    for u in doc.get("unresolved", []):
        unresolved[u["from"]] = unresolved.get(u["from"], 0) + 1
    for c in sorted({f["caller"] for f in found if f["code"] == "unguarded" and f["caller"] in unresolved}):
        out.append({"code": "not-followed", "caller": c, "count": unresolved[c]})
    key = lambda f: (f["code"], f.get("caller", f.get("function", "")), f.get("source", ""), f.get("lean", ""), f.get("text", ""))
    return sorted(out + found, key=key)


def drift(owner, manifest, host):
    mine = [l for l in manifest if l["owner"] == owner]
    by_symbol = {(l["lean"], l["symbol"]): l for l in mine}
    names = {l["lean"] for l in mine}
    out, seen = [], set()
    for h in host:
        key = (h["lean"], h["symbol"])
        if key in by_symbol:
            seen.add(key)
            want = by_symbol[key]["stamp"]
            if "stamp" not in h:
                out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "unstamped", "want": want})
            elif h["stamp"] != want:
                out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "drift", "want": want})
            else:
                out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "ok"})
        elif h["lean"] in names:
            want = sorted(l["symbol"] for l in mine if l["lean"] == h["lean"])[0]
            out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "symbol-mismatch", "want": want})
        else:
            out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "unknown"})
    for key, l in by_symbol.items():
        if key not in seen:
            out.append({"lean": l["lean"], "symbol": l["symbol"], "outcome": "missing"})
    return sorted(out, key=lambda f: (f["lean"], f["symbol"]))


def same(a, b):
    """JSON equality: key order ignored, numbers by value, bools aren't numbers."""
    if isinstance(a, bool) or isinstance(b, bool):
        return a is b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return a == b
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and a == b


def replay(vectors, host):
    out = []
    for case in vectors["cases"]:
        got = host[case["id"]]
        result = {"case": case["id"], "outcome": "ok"}
        for i, (op, want) in enumerate(zip(case["ops"], case["states"])):
            if not same(want, got[i]):
                result = {"case": case["id"], "outcome": "differs", "step": i + 1,
                          "op": op, "want": want, "got": got[i]}
                break
        out.append(result)
    return out


def matches(regex, s):
    """ECMA-262 anchoring: Python's $ also matches before a final newline,
    so the closing $ becomes \\Z."""
    assert regex.endswith("$")
    return re.search(regex[:-1] + r"\Z", s) is not None


def _in_set(items, c):
    return any(c == it if isinstance(it, str) else it[0] <= c <= it[1] for it in items)


def _banned(ban, rest):
    if "startsWith" in ban:
        return rest.startswith(ban["startsWith"])
    return ban["segment"] in rest.split(ban["sep"])


def tree_steps(t, s, i):
    """Every position the pattern tree can stop at, starting from s[i]."""
    if "lit" in t:
        return {i + len(t["lit"])} if s.startswith(t["lit"], i) else set()
    if "set" in t or "notSet" in t:
        neg = "notSet" in t
        return {i + 1} if i < len(s) and _in_set(t["notSet" if neg else "set"], s[i]) != neg else set()
    if "seq" in t:
        front = {i}
        for r in t["seq"]:
            front = {k for j in front for k in tree_steps(r, s, j)}
        return front
    if "alt" in t:
        return {k for r in t["alt"] for k in tree_steps(r, s, i)}
    if "rep" in t:
        lo, hi = t["min"], t["max"]
        out, front, n = set(), {i}, 0
        while front:
            if n >= lo:
                out |= front
            if hi is not None and n == hi:
                break
            # A round that consumes nothing adds nothing once min is met.
            front = {k for j in front for k in tree_steps(t["rep"], s, j) if k > j or n < lo}
            n += 1
        return out
    if "without" in t:
        return set() if any(_banned(b, s[i:]) for b in t["bans"]) else tree_steps(t["without"], s, i)
    raise ValueError(f"unknown pattern tree node {t}")


def tree_matches(tree, s):
    """The generic matcher instruments implement over patterns.json trees."""
    return len(s) in tree_steps(tree, s, 0)


def real_date(s):
    """The YYYY-MM-DD at the start of s exists (proleptic Gregorian)."""
    try:
        y, m, d = int(s[0:4]), int(s[5:7]), int(s[8:10])
    except ValueError:
        return False
    leap = (y % 4 == 0 and y % 100 != 0) or y % 400 == 0
    days = [31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    return 1 <= m <= 12 and 1 <= d <= days[m - 1]


def utc_year_in_range(s):
    """An instant's time in UTC still has a four-digit year."""
    if len(s) <= 20:
        return True
    try:
        secs = int(s[11:13]) * 3600 + int(s[14:16]) * 60 + int(s[17:19])
        off = int(s[20:22]) * 3600 + int(s[23:25]) * 60
        date = (int(s[0:4]), int(s[5:7]), int(s[8:10]))
    except ValueError:
        return True  # not an instant's shape; the tree decides
    if s[19] == "+":
        return date != (0, 1, 1) or off <= secs
    if s[19] == "-":
        return date != (9999, 12, 31) or secs + off < 86400
    return True


def calendar_ok(s):
    return real_date(s) and utc_year_in_range(s)


def pattern_matches(case, s):
    """What instruments check: the tree, plus the calendar where asked."""
    return tree_matches(case["tree"], s) and (not case.get("calendar") or calendar_ok(s))


class WireError(Exception):
    pass


def parse_wire(text):
    """Strict JSON: one value, no duplicate keys, no NaN; numbers kept exact."""
    import decimal

    def pairs(kvs):
        out = {}
        for k, v in kvs:
            if k in out:
                raise WireError(f"duplicate key {k!r}")
            out[k] = v
        return out

    def no_constant(name):
        raise WireError(f"{name} is not JSON")

    try:
        return json.loads(text, object_pairs_hook=pairs, parse_float=decimal.Decimal,
                          parse_constant=no_constant)
    except ValueError as e:
        raise WireError(str(e))


INT64 = (-(2 ** 63), 2 ** 63 - 1)
INSTANT = None  # the instant regex, read from patterns.json in main()
DECIMAL = None


def days_from_civil(y, m, d):
    """Days since 1970-01-01, proleptic Gregorian, for any year (year 0 too)."""
    y -= m <= 2
    era = y // 400
    yoe = y - era * 400
    doy = (153 * (m + (-3 if m > 2 else 9)) + 2) // 5 + d - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def civil_from_days(z):
    z += 719468
    era = z // 146097
    doe = z - era * 146097
    yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
    doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
    mp = (5 * doy + 2) // 153
    d = doy - (153 * mp + 2) // 5 + 1
    m = mp + (3 if mp < 10 else -9)
    return yoe + era * 400 + (m <= 2), m, d


def read_instant(s):
    if not matches(INSTANT, s):
        raise WireError("not an instant")
    y, mo, d, h, mi, se = (int(s[a:b]) for a, b in ((0, 4), (5, 7), (8, 10), (11, 13), (14, 16), (17, 19)))
    t = days_from_civil(y, mo, d) * 86400 + h * 3600 + mi * 60 + se
    if s[19] != "Z":
        off = int(s[20:22]) * 3600 + int(s[23:25]) * 60
        t = t - off if s[19] == "+" else t + off
    y, mo, d = civil_from_days(t // 86400)
    r = t % 86400
    return f"{y:04d}-{mo:02d}-{d:02d}T{r // 3600:02d}:{r % 3600 // 60:02d}:{r % 60:02d}Z"


def whole(v):
    import decimal
    if isinstance(v, bool) or not isinstance(v, (int, decimal.Decimal)):
        raise WireError("want a whole number")
    if isinstance(v, decimal.Decimal):
        if v != v.to_integral_value():
            raise WireError("not whole")
        v = int(v)
    return v


def read_wire(schema, v):
    """Read v as the schema says and give back what a codec writes."""
    if "const" in schema:
        if v != schema["const"] or isinstance(v, bool):
            raise WireError("not the constant")
        return v
    if "enum" in schema:
        if not isinstance(v, str) or v not in schema["enum"]:
            raise WireError("not in the enum")
        return v
    if "oneOf" in schema:
        got = []
        for alt in schema["oneOf"]:
            try:
                got.append(read_wire(alt, v))
            except WireError:
                pass
        if len(got) != 1:
            raise WireError("not exactly one alternative")
        return got[0]
    t = schema["type"]
    if t == "boolean":
        if not isinstance(v, bool):
            raise WireError("want a boolean")
        return v
    if t == "integer":
        n = whole(v)
        if not INT64[0] <= n <= INT64[1]:
            raise WireError("outside signed 64-bit")
        if n < schema.get("minimum", n) or n > schema.get("maximum", n) or n % schema.get("multipleOf", 1):
            raise WireError("out of bounds")
        return n
    if t == "string":
        if not isinstance(v, str):
            raise WireError("want a string")
        pat = schema.get("pattern")
        if pat == DECIMAL:
            bounds = schema.get("x-tribrach", {})
            if not matches(pat, v) or not INT64[0] <= int(v) <= INT64[1] \
                    or not bounds.get("minimum", int(v)) <= int(v) <= bounds.get("maximum", int(v)):
                raise WireError("not a decimal in bounds")
            return str(int(v))
        if pat == INSTANT:
            if not calendar_ok(v):
                raise WireError("not a day that exists")
            return read_instant(v)
        if not schema.get("minLength", 0) <= len(v) <= schema.get("maxLength", len(v)):
            raise WireError("wrong length")
        if pat is not None and not matches(pat, v):
            raise WireError("pattern")
        return v
    if t == "array":
        if not isinstance(v, list) or not schema.get("minItems", 0) <= len(v) <= schema.get("maxItems", len(v)):
            raise WireError("want an array of the right length")
        return [read_wire(schema["items"], x) for x in v]
    if t == "object":
        if not isinstance(v, dict):
            raise WireError("want an object")
        props = schema["properties"]
        if any(k not in props for k in v) or any(k not in v for k in schema.get("required", [])):
            raise WireError("keys")
        return {k: read_wire(props[k], x) for k, x in v.items()}
    raise ValueError(f"schema not covered: {schema}")


def wire(schema, text):
    try:
        return {"output": read_wire(schema, parse_wire(text))}
    except WireError:
        return {"error": True}


# --- tables.json: the reference store -------------------------------------

def check_holds(check, row, patterns=None):
    """One table check on one row; every check but notNull passes on null."""
    v = row.get(check["column"])
    k = check["kind"]
    if k == "notNull":
        return v is not None
    if v is None:
        return True
    num = isinstance(v, int) and not isinstance(v, bool)
    if k == "range":
        return num and check.get("min", v) <= v <= check.get("max", v)
    if k == "multipleOf":
        return num and v % check["n"] == 0
    if k == "length":
        return isinstance(v, str) and check.get("min", 0) <= len(v) <= check.get("max", len(v))
    if k == "pattern":
        return isinstance(v, str) and pattern_matches(check, v)
    if k == "oneOf":
        return isinstance(v, str) and v in check["values"]
    if k == "equals":
        return v == check["value"] and type(v) is type(check["value"])
    if k == "shape":
        try:
            read_wire(check["schema"], v)
            return True
        except WireError:
            return False
    raise ValueError(f"unknown check {k}")


class Refused(Exception):
    def __init__(self, reason, detail):
        self.reason, self.detail = reason, detail


def key(row, cols):
    return [row.get(c) for c in cols]


def insert(tables, db, name, row, patterns):
    if name not in tables:
        raise Refused("unknown-table", name)
    t = tables[name]
    cols = {c["name"] for c in t["columns"]}
    for c in row:
        if c not in cols:
            raise Refused("unknown-column", c)
    for ch in t["checks"]:
        if not check_holds(ch, row, patterns):
            raise Refused("check", ch["id"])
    rows = db[name]
    if any(key(r, t["primaryKey"]) == key(row, t["primaryKey"]) for r in rows):
        raise Refused("primary-key", ",".join(t["primaryKey"]))
    for u in t["unique"]:
        if None not in key(row, u) and any(key(r, u) == key(row, u) for r in rows):
            raise Refused("unique", ",".join(u))
    for fk in t["foreignKeys"]:
        k = key(row, fk["columns"])
        if None not in k and not any(key(r, fk["refColumns"]) == k for r in db[fk["table"]]):
            raise Refused("foreign-key", f"{','.join(fk['columns'])}->{fk['table']}")
    rows.append(dict(row))


def delete_rows(tables, db, name, gone, depth):
    if depth == 0:
        raise Refused("cascade-depth", name)
    db[name] = [r for r in db[name] if r not in gone]
    for child in tables.values():
        for fk in child["foreignKeys"]:
            if fk["table"] != name:
                continue
            refs = [key(g, fk["refColumns"]) for g in gone]
            kids = [r for r in db[child["name"]]
                    if None not in key(r, fk["columns"]) and key(r, fk["columns"]) in refs]
            if not kids:
                continue
            if fk["onDelete"] == "restrict":
                raise Refused("restrict", f"{child['name']}.{','.join(fk['columns'])}->{name}")
            if fk["onDelete"] == "setNull":
                for r in db[child["name"]]:
                    if r in kids:
                        for c in fk["columns"]:
                            r[c] = None
            else:
                delete_rows(tables, db, child["name"], kids, depth - 1)


def migrate(spec, version, db, patterns):
    """Move db to the named version's tables: keep the kept columns, drop the
    dropped tables, and insert every row again in table order."""
    found = [v for v in spec.get("versions", []) if v["name"] == version]
    if not found:
        raise Refused("unknown-version", version)
    tables = {t["name"]: t for t in found[0]["tables"]}
    new = {n: [] for n in tables}
    for t in found[0]["tables"]:
        for r in db.get(t["name"], []):
            row = {c["name"]: r.get(c["name"]) for c in t["columns"]}
            insert(tables, new, t["name"], {k: v for k, v in row.items() if v is not None}, patterns)
    return tables, new


def run_tables(spec, case, patterns):
    import copy
    tables = {t["name"]: t for t in spec["tables"]}
    db = {t["name"]: [] for t in spec["tables"]}
    for i, step in enumerate(case["steps"]):
        trial = copy.deepcopy(db)
        try:
            if "insert" in step:
                insert(tables, trial, step["insert"], step["row"], patterns)
            elif "migrate" in step:
                tables, trial = migrate(spec, step["migrate"], trial, patterns)
            else:
                if step["delete"] not in tables:
                    raise Refused("unknown-table", step["delete"])
                t = tables[step["delete"]]
                gone = [r for r in trial[step["delete"]]
                        if key(r, t["primaryKey"]) == key(step["key"], t["primaryKey"])]
                if gone:
                    delete_rows(tables, trial, step["delete"], gone, len(tables) + 1)
        except Refused as e:
            return {"refused": {"step": i, "reason": e.reason, "detail": e.detail}}
        db = trial
    return {"rows": {n: [{k: v for k, v in r.items() if v is not None} for r in rows]
                     for n, rows in db.items()}}


# --- evidence.json: combining evidence and keying claims -------------------

LEVELS = ["refuted", "unknown", "assumed", "observed", "tested", "checked", "proved"]


def level_best(ls):
    """Several pieces for one claim: a refutation wins, else the strongest."""
    if not ls:
        return "unknown"
    if "refuted" in ls:
        return "refuted"
    return max(ls, key=LEVELS.index)


def level_all(ls):
    """A claim that needs every one: the weakest decides."""
    return min(ls, key=LEVELS.index) if ls else "proved"


def claim_key(section, claim):
    return f"contract:{claim['contract']}" if "contract" in claim else f"{section}/{claim['subject']}"


def evidence_expect(doc):
    claims = [(s["name"], c) for s in doc["sections"] for c in s["claims"]]
    keys = [claim_key(n, c) for n, c in claims]
    dups = []
    for k in keys:
        if keys.count(k) > 1 and k not in dups:
            dups.append(k)
    return {"level": level_all([c["level"] for _, c in claims]), "keys": keys, "duplicates": dups}


# --- store-plan.json: run plans, runs and the evidence they are -----------

def plan_agrees(expect, seen):
    if expect == "ok" or seen in ("ok", "blocked"):
        return expect == seen or (isinstance(expect, dict) and "blocks" in expect and seen == "blocked")
    if "refused" in expect:
        return "refused" in seen and seen["refused"].get("code") == expect["code"] \
            and seen["refused"].get("constraint") == expect.get("constraint")
    for k in ("rows", "value"):
        if k in expect:
            return k in seen and seen[k] == expect[k]
    return False


def plan_outcome(case, observed):
    for n, step in enumerate(case["steps"], 1):
        if n > len(observed):
            return {"outcome": "error", "step": n, "message": "no observation"}
        seen = observed[n - 1]
        if isinstance(seen, dict) and "failed" in seen:
            return {"outcome": "error", "step": n, "message": seen["failed"]}
        if not plan_agrees(step["expect"], seen):
            return {"outcome": "differs", "step": n, "want": step["expect"], "got": seen}
    return {"outcome": "ok"}


def compact(j):
    return json.dumps(j, separators=(",", ":"), ensure_ascii=False, sort_keys=True)


def plan_render(cid, o):
    if o["outcome"] == "ok":
        return f"{cid}: ok"
    if o["outcome"] == "differs":
        return f"{cid}: step {o['step']} wanted {compact(o['want'])}, got {compact(o['got'])}"
    return f"{cid}: step {o['step']} failed: {o['message']}"


def plan_run(plan, run):
    """What Tribrach.StorePlan reads from a run: outcomes and the claim."""
    seen = {c["id"]: c["observed"] for c in run["cases"]}
    outcomes = []
    for c in plan["cases"]:
        o = plan_outcome(c, seen[c["id"]]) if c["id"] in seen else {"outcome": "error", "step": 0, "message": "not run"}
        outcomes.append({"case": c["id"], **o})
    if any(o["outcome"] == "differs" for o in outcomes):
        level, trace = "refuted", [plan_render(o["case"], o) for o in outcomes if o["outcome"] == "differs"]
    elif all(o["outcome"] == "ok" for o in outcomes):
        level, trace = "tested", []
    else:
        level, trace = "unknown", [plan_render(o["case"], o) for o in outcomes if o["outcome"] != "ok"]
    claim = {"subject": plan["claim"]["subject"], "statement": plan["claim"]["statement"], "level": level,
             "source": f"{plan['store']} run plan ({plan['dialect']})",
             "scope": f"{len(plan['cases'])} cases on {run['server']}"}
    if trace:
        claim["trace"] = trace
    return outcomes, claim


# --- readiness.json: obligations against evidence ---------------------------

def finding(key, claim, report_title):
    out = {"key": key, "level": claim["level"], "statement": claim["statement"],
           "source": claim["source"], "report": report_title}
    for k in ("scope", "contract", "revision", "trace"):
        if k in claim:
            out[k] = claim[k]
    return out


def readiness(spec, reports):
    """tribrach.readiness.v1, as Tribrach.Readiness.evaluate writes it."""
    found = []
    for r in reports:
        for s in r["sections"]:
            for c in s["claims"]:
                found.append(finding(claim_key(s["name"], c), c, r["title"]))
    plain = {}
    for r in reports:
        for s in r["sections"]:
            for c in s["claims"]:
                if "contract" in c:
                    plain.setdefault(f"{s['name']}/{c['subject']}", finding(claim_key(s["name"], c), c, r["title"]))
    first = {}
    for f in found:
        first.setdefault(f["key"], f)
    for k, f in plain.items():
        first.setdefault(k, f)
    results = []
    for o in spec["obligations"]:
        fs = [first[k] for k in o["claims"] if k in first]
        missing = [k for k in o["claims"] if k not in first]
        levels = [f["level"] for f in fs]
        if not missing and fs:
            level = level_all(levels)
        else:
            level = "refuted" if "refuted" in levels else "unknown"
        if "refuted" in levels:
            status = "blocked"
        elif missing or not fs or LEVELS.index(level) < LEVELS.index(o["needs"]):
            status = "unresolved"
        elif "assumed" in levels:
            status = "met-assuming"
        else:
            status = "met"
        mandatory = o.get("mandatory", True)
        results.append({"id": o["id"], "kind": o["kind"], "statement": o["statement"], "mandatory": mandatory,
                        "needs": o["needs"], "level": level, "status": status, "claims": fs, "missing": missing})
    reasons = []
    for r in results:
        if not (r["mandatory"] and r["status"] in ("blocked", "unresolved")):
            continue
        if r["status"] == "blocked":
            reasons.append(f"{r['id']}: refuted by {', '.join(f['key'] for f in r['claims'] if f['level'] == 'refuted')}")
        elif r["missing"]:
            reasons.append(f"{r['id']}: no evidence for {', '.join(r['missing'])}")
        else:
            reasons.append(f"{r['id']}: {r['level']}, needs {r['needs']}")
    if reasons:
        verdict = "not-ready"
    elif any(r["mandatory"] and r["status"] == "met-assuming" for r in results):
        verdict = "ready-assuming"
    else:
        verdict = "ready"
    reps = []
    for r in reports:
        e = {"title": r["title"], "level": evidence_expect(r)["level"]}
        if "provenance" in r:
            e["provenance"] = r["provenance"]
        reps.append(e)
    return {"format": "tribrach.readiness.v1", "title": spec["title"], "verdict": verdict, "reasons": reasons,
            "reports": reps, "obligations": results, "assumptions": [f for f in found if f["level"] == "assumed"]}


CHANGES = ["refuted", "weaker", "revised", "keyed", "removed", "added", "stronger"]


def level_change(b, h):
    rank = LEVELS.index
    if h["level"] == "refuted" and b["level"] != "refuted":
        return ["refuted"]
    if rank(h["level"]) < rank(b["level"]):
        return ["weaker"]
    if rank(b["level"]) < rank(h["level"]):
        return ["stronger"]
    return []


def classify(b, h):
    out = level_change(b, h)
    if b.get("revision") != h.get("revision") or b.get("stamp") != h.get("stamp"):
        out.append("revised")
    return out


def keyed(doc):
    return [(claim_key(s["name"], c), c) for s in doc["sections"] for c in s["claims"]]


def keyed_plain(doc):
    return [(claim_key(s["name"], c), f"{s['name']}/{c['subject']}", c) for s in doc["sections"] for c in s["claims"]]


def rekeyed(base, head):
    """Base and head keys of claims that only gained or lost a contract id."""
    bks = [k for k, _ in keyed(base)]
    hks = [k for k, _ in keyed(head)]
    new = [(k, p, c) for k, p, c in keyed_plain(head) if k not in bks]
    out = []
    for k, p, b in keyed_plain(base):
        if k in hks:
            continue
        for hk, hp, h in new:
            if hp == p and ("contract" not in b or "contract" not in h) and hk not in [x for _, x in out]:
                out.append((k, hk))
                break
    return out


def brief(c):
    return {"level": c["level"], "statement": c["statement"],
            **{k: c[k] for k in ("revision", "stamp") if k in c}}


def rule_matches(rule, contract):
    pat = rule["match"]
    if pat == "*":
        return True
    if contract is None:
        return False
    return contract.startswith(pat[:-1]) if pat.endswith("*") else contract == pat


def owners_of(rules, contract):
    """The last matching rule's owners (tribrach.owners.v1)."""
    hits = [r for r in rules if rule_matches(r, contract)]
    return hits[-1]["owners"] if hits else []


NEEDS_OWNER = {"weaker", "refuted", "removed", "revised"}


def evidence_diff(base, head, rules=None):
    """tribrach.evidence-diff.v1, as Tribrach.Evidence.diffJson writes it."""
    bs, hs = keyed(base), keyed(head)
    find = lambda k, cs: next((c for kk, c in cs if kk == k), None)
    rk = dict(rekeyed(base, head))
    entries = []
    for k, b in bs:
        h = find(k, hs)
        if h is None and k in rk:
            entries.append({"key": rk[k], "previous": k, "changes": level_change(b, find(rk[k], hs)) + ["keyed"],
                            "base": brief(b), "head": brief(find(rk[k], hs))})
        elif h is None:
            entries.append({"key": k, "changes": ["removed"], "base": brief(b)})
        elif classify(b, h):
            entries.append({"key": k, "changes": classify(b, h), "base": brief(b), "head": brief(h)})
    for k, h in hs:
        if find(k, bs) is None and k not in rk.values():
            entries.append({"key": k, "changes": (["refuted"] if h["level"] == "refuted" else []) + ["added"], "head": brief(h)})
    out = {"format": "tribrach.evidence-diff.v1",
           "base": {"title": base["title"], "level": evidence_expect(base)["level"]},
           "head": {"title": head["title"], "level": evidence_expect(head)["level"]},
           "counts": {c: sum(c in e["changes"] for e in entries) for c in CHANGES},
           "entries": entries}
    if rules:
        asked = set()
        for e in entries:
            claim = next(c for k, c in (keyed(head) + keyed(base)) if k == e["key"])
            owners = owners_of(rules, claim.get("contract"))
            if owners:
                e["owners"] = owners
            if NEEDS_OWNER & set(e["changes"]):
                asked |= set(owners)
        out["approvals"] = sorted(asked)
    return out


def normalize_stmt(s):
    return " ".join(s.upper().split())


def in_order(s, keywords):
    for k in keywords:
        i = s.find(normalize_stmt(k))
        if i < 0:
            return False
        s = s[i + len(normalize_stmt(k)):]
    return True


def facet_classify(fs, store, major, stmt):
    s = normalize_stmt(stmt)
    out = []
    for r in fs["rules"]:
        if r["store"] != store or ("since" in r and major < r["since"]) or ("before" in r and major >= r["before"]):
            continue
        if in_order(s, r["keywords"]) and not any(in_order(s, [k]) for k in r.get("excluding", [])):
            out.append({"rule": r["id"], "values": r["values"]})
    return out


def at_path(j, path):
    if not path:
        return j
    for k in path.split("."):
        if not isinstance(j, dict) or k not in j:
            return None
        j = j[k]
    return j


def read_findings(l, report):
    shape, tool = l["report"], l["tool"]
    arr = at_path(report, shape.get("findings", ""))
    if arr is None:
        raise ValueError(f"{tool} report has no {shape.get('findings', '')}")
    if not isinstance(arr, list):
        raise ValueError(f"{tool} report: findings are not an array")
    out = []
    for f in arr:
        line = at_path(f, shape["line"])
        if not isinstance(line, int) or isinstance(line, bool) or line < 0:
            raise ValueError(f"{tool} finding has no line at {shape['line']}")
        vals = {}
        for what in ("file", "rule", "message"):
            v = at_path(f, shape[what])
            if not isinstance(v, str):
                raise ValueError(f"{tool} finding has no {what} at {shape[what]}")
            vals[what] = v
        line = line + 1 - shape.get("lineBase", 1)
        out.append({"file": vals["file"], "line": line, "rule": vals["rule"], "message": vals["message"]})
    return out


def facet_import(fs, l, version, files, report):
    try:
        fds = read_findings(l, report)
    except ValueError as e:
        return {"error": str(e)}
    facets_of = lambda rule: next((r["facets"] for r in l["rules"] if r["rule"] == rule), [])
    covered = [f for f in fs["facets"] if any(f["id"] in r["facets"] for r in l["rules"])]
    fls = []
    for x in files + [f["file"] for f in fds]:
        if x not in fls:
            fls.append(x)
    sections = []
    for f in covered:
        claims = []
        for file in fls:
            hits = [h for h in fds if h["file"] == file and f["id"] in facets_of(h["rule"])]
            c = {"subject": file, "statement": f["statement"], "level": "refuted" if hits else "tested",
                 "source": f"{l['tool']} report", "scope": f"{l['tool']} {version}"}
            if hits:
                safer = f" (safer: {f['safer']})" if "safer" in f else ""
                c["trace"] = [f"line {h['line']}: {h['rule']}: {h['message']}{safer}" for h in hits]
            claims.append(c)
        sections.append({"name": f["id"], "claims": claims})
    level = level_all([c["level"] for s in sections for c in s["claims"]])
    statement = []
    for h in fds:
        if not facets_of(h["rule"]):
            continue
        fcs = [f for f in fs["facets"] if f["id"] in facets_of(h["rule"])]
        statement.append({
            "id": f"{h['file']}:{h['line']}:{h['rule']}", "title": h["message"], "kind": "statement",
            "location": {"statement": {"file": h["file"], "line": h["line"]}}, "level": "refuted",
            "source": f"{l['tool']} {version}, rule {h['rule']}", "without": "unknown",
            "why": f"{l['tool']} reports {h['rule']}, so the statement breaks: " + "; ".join(f"{f['id']} ({f['statement']})" for f in fcs),
            "remedies": [{"id": f"safer.{f['id']}", "about": f["safer"], "level": "assumed", "source": "facets file"} for f in fcs if "safer" in f],
            "assumptions": [], "verdict": "needs-decision"})
    return {"findings": fds,
            "report": {"format": "tribrach.evidence.v1", "title": f"{l['tool']} {version}", "level": level, "sections": sections},
            "unmapped": [h for h in fds if not facets_of(h["rule"])],
            "statementFindings": {"format": "tribrach.findings.v1", "about": f"{l['tool']} {version}", "findings": statement}}


def facet_issues(fs):
    known = [f["id"] for f in fs["facets"]]
    out = [f"TR0811 rule {r['id']} names facet {v['facet']}, which isn't defined"
           for r in fs["rules"] for v in r["values"] if v["facet"] not in known]
    out += [f"TR0811 {l['tool']} rule {r['rule']} names facet {f}, which isn't defined"
            for l in fs["linters"] for r in l["rules"] for f in r["facets"] if f not in known]

    def dup(what, ids):
        seen = []
        for i in ids:
            if ids.count(i) > 1 and i not in seen:
                seen.append(i)
        return [f"TR0812 {what} {i} appears twice" for i in seen]
    out += dup("rule", [r["id"] for r in fs["rules"]])
    for l in fs["linters"]:
        out += dup(f"{l['tool']} rule", [r["rule"] for r in l["rules"]])
    return out
def fill(tmpl, vals):
    """Fill {key} placeholders in one pass; unknown keys stay as written."""
    parts = tmpl.split("{")
    out = parts[0]
    for part in parts[1:]:
        if "}" in part:
            k, rest = part.split("}", 1)
            if k in vals:
                out += vals[k] + rest
                continue
        out += "{" + part
    return out


def placeholders(tmpl):
    return [p.split("}", 1)[0] for p in tmpl.split("{")[1:] if "}" in p]


def quote(q, s):
    return q["start"] + s.replace(q["stop"], q["escape"]) + q["stop"]


class DialectError(Exception):
    pass


def need(what, v):
    if v is None:
        raise DialectError(f"dialect has no {what}")
    return v


def dialect_caps(d):
    ch, od = d["checks"], d["onDelete"]
    caps = {"notNull", "primaryKey", "unique", "foreignKey"}
    caps |= {k for k in ("range", "length", "multipleOf", "oneOf", "equals") if k in ch}
    caps |= {k for k in ("cascade", "setNull") if k in od}
    caps |= {f"pattern:{n}" for n in ch.get("pattern", {}).get("names", [])}
    return caps


def literal(d, v):
    if isinstance(v, bool):
        return d["templates"]["boolTrue" if v else "boolFalse"]
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return quote(d["literal"], v)
    raise DialectError(f"no literal for {json.dumps(v, separators=(',', ':'))}")


def check_expr(d, c):
    col, ch, t = quote(d["ident"], c["column"]), d["checks"], d["templates"]
    kind = c["kind"]
    if kind in ("range", "length"):
        b = need(kind, ch.get(kind))
        parts = ([fill(b["min"], {"column": col, "min": str(c["min"])})] if "min" in c else []) + \
                ([fill(b["max"], {"column": col, "max": str(c["max"])})] if "max" in c else [])
        if not parts:
            raise DialectError(f"check on {col} bounds nothing")
        return t["conj"].join(parts)
    if kind == "multipleOf":
        return fill(need(kind, ch.get(kind)), {"column": col, "n": str(c["n"])})
    if kind == "pattern":
        return fill(need(kind, ch.get(kind))["expr"], {"column": col, "regex": quote(d["literal"], c["regex"])})
    if kind == "oneOf":
        return fill(need(kind, ch.get(kind)), {"column": col, "values": t["listSep"].join(quote(d["literal"], v) for v in c["values"])})
    if kind == "equals":
        tmpl = need(kind, ch.get(kind))
        return fill(tmpl, {"column": col, "value": literal(d, c["value"])})
    raise DialectError(f"{kind} is not a store check")


def name_of(d, tmpl, vals):
    n = fill(tmpl, vals)
    m = d["naming"].get("maxLength")
    if m is not None and len(n.encode()) > m:
        raise DialectError(f"name {n} is longer than {m} bytes")
    return n


def render_table(d, t):
    caps = dialect_caps(d)
    store = [c for c in t["checks"] if c["needs"] in caps]
    app = [c["id"] for c in t["checks"] if c["needs"] not in caps]
    q, tm, nm = (lambda s: quote(d["ident"], s)), d["templates"], d["naming"]
    cols = lambda cs: tm["listSep"].join(q(c) for c in cs)
    not_null = [c["column"] for c in store if c["kind"] == "notNull"]
    items = [fill(tm["column"], {"column": q(c["name"]), "type": d["types"][c["kind"]],
                                 "notNull": tm["notNull"] if c["name"] in not_null else ""}) for c in t["columns"]]
    names = [{"name": fill(nm["notNull"], {"table": t["name"], "column": c}), "table": t["name"],
              "refusals": [{"reason": "check", "detail": f"{t['name']}.{c}.notNull"}], "kind": "notNull"} for c in not_null]
    named = lambda n, rs, kind: names.append({"name": n, "table": t["name"], "refusals": rs, "kind": kind})
    if t["primaryKey"]:
        n = name_of(d, nm["primaryKey"], {"table": t["name"]})
        items.append(fill(tm["primaryKey"], {"name": q(n), "columns": cols(t["primaryKey"])}))
        named(n, [{"reason": "primary-key", "detail": ",".join(t["primaryKey"])}], "primaryKey")
    for i, u in enumerate(t["unique"], 1):
        n = name_of(d, nm["unique"], {"table": t["name"], "n": str(i)})
        items.append(fill(tm["unique"], {"name": q(n), "columns": cols(u)}))
        named(n, [{"reason": "unique", "detail": ",".join(u)}], "unique")
    for i, fk in enumerate(t["foreignKeys"], 1):
        n = name_of(d, nm["foreignKey"], {"table": t["name"], "n": str(i)})
        rule = fk["onDelete"]
        od = d["onDelete"]["restrict"] if rule == "restrict" else need(f"{rule} delete rule", d["onDelete"].get(rule))
        items.append(fill(tm["foreignKey"], {"name": q(n), "columns": cols(fk["columns"]), "refTable": q(fk["table"]),
                                             "refColumns": cols(fk["refColumns"]), "onDelete": od}))
        k = ",".join(fk["columns"])
        named(n, [{"reason": "foreign-key", "detail": f"{k}->{fk['table']}"}] +
              ([{"reason": "restrict", "detail": f"{t['name']}.{k}->{fk['table']}"}] if rule == "restrict" else []), "foreignKey")
    for i, c in enumerate([c for c in store if c["kind"] != "notNull"], 1):
        n = name_of(d, nm["check"], {"table": t["name"], "n": str(i)})
        items.append(fill(tm["check"], {"name": q(n), "expr": check_expr(d, c)}))
        named(n, [{"reason": "check", "detail": c["id"]}], "check")
    return fill(tm["createTable"], {"table": q(t["name"]), "items": tm["itemSep"].join(items)}), names, app


def render(d, tables):
    try:
        parts = [render_table(d, t) for t in tables]
    except DialectError as e:
        return {"error": str(e)}
    return {"setup": [p[0] for p in parts], "names": [n for p in parts for n in p[1]], "app": [a for p in parts for a in p[2]]}


def dialect_refusal(d, rendered, op, code, name):
    named = next((n for n in rendered["names"] if n["name"] == name), None)
    for e in d["errors"]:
        if e["code"] != code or e.get("on", "any") not in ("any", op):
            continue
        if not e.get("lookup", True):
            return {"reason": e["reason"], "detail": name}
        if named and "kind" in e and e["kind"] != named["kind"]:
            continue
        r = next((r for r in (named or {}).get("refusals", []) if r["reason"] == e["reason"]), None)
        if r:
            return r
    return None


DIALECT_PLACEHOLDERS = {
    ("templates", "createTable"): ["table", "items"], ("templates", "column"): ["column", "type", "notNull"],
    ("templates", "primaryKey"): ["name", "columns"], ("templates", "unique"): ["name", "columns"],
    ("templates", "foreignKey"): ["name", "columns", "refTable", "refColumns", "onDelete"],
    ("templates", "check"): ["name", "expr"], ("templates", "insert"): ["table", "columns", "values"],
    ("templates", "delete"): ["table", "key"], ("templates", "select"): ["table", "columns", "order"],
    ("templates", "param"): ["n"], ("templates", "keyEq"): ["column", "param"], ("templates", "orderBy"): ["column"],
    ("templates", "orderText"): ["column"], ("naming", "primaryKey"): ["table"], ("naming", "unique"): ["table", "n"],
    ("naming", "foreignKey"): ["table", "n"], ("naming", "check"): ["table", "n"], ("naming", "notNull"): ["table", "column"],
}


FILL_PLACEHOLDERS = {
    "addColumn": ["table", "column", "type"], "update": ["table", "column", "expr"],
    "addCheck": ["table", "name", "expr"], "setNotNull": ["table", "column"],
    "add": ["a", "b"], "sub": ["a", "b"], "mul": ["a", "b"], "div": ["a", "n"],
    "max": ["a", "b"], "min": ["a", "b"], "null": []}

COUNT_PLACEHOLDERS = {"count": ["table", "failing"], "sample": ["table", "columns", "failing", "order", "n"],
                      "isNull": ["value"], "fails": ["check"]}


def dialect_issues(d):
    slots = [(f"{a}.{b}", d[a][b], keys) for (a, b), keys in DIALECT_PLACEHOLDERS.items()]
    ch = d["checks"]
    for k in ("range", "length"):
        if k in ch:
            slots += [(f"checks.{k}.min", ch[k]["min"], ["column", "min"]), (f"checks.{k}.max", ch[k]["max"], ["column", "max"])]
    for k, extra in (("multipleOf", "n"), ("oneOf", "values"), ("equals", "value")):
        if k in ch:
            slots.append((f"checks.{k}", ch[k], ["column", extra]))
    if "pattern" in ch:
        slots.append(("checks.pattern.expr", ch["pattern"]["expr"], ["column", "regex"]))
    cnt = d.get("counts")
    if cnt:
        slots += [(f"counts.{k}", cnt[k], keys) for k, keys in COUNT_PLACEHOLDERS.items()]
    fills = d.get("fills")
    if fills:
        slots += [(f"fills.{k}", fills[k], keys) for k, keys in FILL_PLACEHOLDERS.items()]
    order = ["templates.createTable", "templates.column", "templates.primaryKey", "templates.unique", "templates.foreignKey",
             "templates.check", "templates.insert", "templates.delete", "templates.select", "templates.param",
             "templates.keyEq", "templates.orderBy", "templates.orderText", "naming.primaryKey", "naming.unique", "naming.foreignKey", "naming.check", "naming.notNull",
             "checks.range.min", "checks.range.max", "checks.length.min", "checks.length.max", "checks.multipleOf",
             "checks.pattern.expr", "checks.oneOf", "checks.equals"] + [f"fills.{k}" for k in FILL_PLACEHOLDERS] + [f"counts.{k}" for k in COUNT_PLACEHOLDERS]
    slots.sort(key=lambda s: order.index(s[0]))
    return [f"TR0801 dialect {d['id']}: {w} names {{{k}}}, which it is never given"
            for w, tmpl, keys in slots for k in placeholders(tmpl) if k not in keys]


# --- fill.json: what a fill does to a row ----------------------------------

def _int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def eval_expr(e, row):
    """An Expr's value on a row: an int, or None. Division truncates toward zero."""
    if "col" in e:
        v = row.get(e["col"])
        return v if _int(v) else None
    if "lit" in e:
        return e["lit"]
    op, args = e["op"], e["args"]
    if op == "div":
        a, n = eval_expr(args[0], row), args[1]["lit"]
        if a is None or n == 0:
            return None
        q = abs(a) // n
        return -q if a < 0 else q
    x, y = eval_expr(args[0], row), eval_expr(args[1], row)
    if x is None or y is None:
        return None
    return {"add": x + y, "sub": x - y, "mul": x * y, "max": max(x, y), "min": min(x, y)}[op]


def verdict(table, row, patterns):
    fails = [c["id"] for c in table["checks"] if not check_holds(c, row, patterns)]
    return {"accepts": not fails, "fails": fails}


def fill_outcome(fs, row, patterns):
    value = eval_expr(fs["fill"]["expr"], row)
    filled = dict(row)
    filled[fs["fill"]["col"]] = value
    return {"old": verdict(fs["old"], row, patterns), "value": value, "new": verdict(fs["new"], filled, patterns)}


# --- findings.json: the verdict rule ---------------------------------------

STRONG = {"tested", "checked", "proved"}


def finding_verdict(f, count):
    """The verdict for a finding (tribrach.findings.v1) and its count on one database, or None."""
    states = [a["state"] for a in f["assumptions"]]
    if f["kind"] == "rows" and count is not None and count["failing"] > 0:
        return "blocked"
    level = f["without"] if "rejected" in states else f["level"]
    if level == "refuted":
        return "needs-decision" if f["kind"] == "statement" or count is not None else "unknown"
    if level in STRONG:
        return "needs-decision" if "unconfirmed" in states else "safe"
    return "unknown"


# Kernels (tribrach.kernel.v1): eval and typeErrors in Tribrach.Kernel.

NONE = {"none": None}


def k_field(v, f):
    if "tag" in v:
        for n, x in v["fields"]:
            if n == f:
                return x
    return NONE


def k_tag(v):
    if "tag" in v:
        return v["tag"]
    return "none" if "none" in v else "some" if "some" in v else ""


def k_scalar_eq(a, b):
    for k in ("int", "str", "bool"):
        if k in a and k in b:
            return a[k] == b[k]
    return False


def k_true(v):
    return v.get("bool") is True


def k_eval(env, e):
    """What an expression means: eval in Tribrach.Kernel."""
    if "var" in e:
        return env.get(e["var"], NONE)
    for k in ("int", "str", "bool"):
        if k in e:
            return {k: e[k]}
    if "get" in e:
        return k_field(k_eval(env, e["get"]), e["field"])
    if "eq" in e:
        return {"bool": k_scalar_eq(k_eval(env, e["eq"][0]), k_eval(env, e["eq"][1]))}
    if "and" in e:
        return {"bool": k_true(k_eval(env, e["and"][0])) and k_true(k_eval(env, e["and"][1]))}
    if "not" in e:
        return {"bool": not k_true(k_eval(env, e["not"]))}
    if "if" in e:
        return k_eval(env, e["then"] if k_true(k_eval(env, e["if"])) else e["else"])
    if "is" in e:
        return {"bool": k_tag(k_eval(env, e["is"])) == e["tag"]}
    if "val" in e:
        v = k_eval(env, e["val"])
        return v["some"] if "some" in v else NONE
    if "mk" in e:
        return {"tag": e["tag"], "fields": [[n, k_eval(env, x)] for n, x in e["fields"]]}
    raise ValueError(f"unknown expression {e}")


def k_disagreements(k):
    """Indexes of the cases whose output the body doesn't give."""
    return [i for i, c in enumerate(k["cases"]) if not same(k_eval(dict(c["inputs"]), k["body"]), c["output"])]


def k_decl_name(d):
    return d.get("record") or d.get("enum") or d.get("union")


def k_render(t):
    if isinstance(t, str):
        return t
    return t["named"] if "named" in t else "opt " + k_render(t["opt"])


def k_fields_match(want, got):
    return len(want) == len(got) and all(f["name"] == n and f["type"] == t for f, (n, t) in zip(want, got))


class KernelTypeError(Exception):
    pass


def k_infer(decls, params, e):
    by = {}
    for d in decls:
        by.setdefault(k_decl_name(d), d)  # the first, as List.find? does

    def infer(e):
        if "var" in e:
            p = next((p for p in params if p["name"] == e["var"]), None)
            if p is None:
                raise KernelTypeError(f"unknown parameter {e['var']}")
            return p["type"]
        for k in ("int", "str", "bool"):
            if k in e:
                return k
        if "get" in e:
            t, f = infer(e["get"]), e["field"]
            d = by.get(t["named"]) if isinstance(t, dict) and "named" in t else None
            if d is None or "record" not in d:
                raise KernelTypeError(f"get {f} needs a record, not {k_render(t)}")
            fd = next((x for x in d["fields"] if x["name"] == f), None)
            if fd is None:
                raise KernelTypeError(f"{t['named']} has no field {f}")
            return fd["type"]
        if "eq" in e:
            ta, tb = infer(e["eq"][0]), infer(e["eq"][1])
            if ta in ("int", "str", "bool") and ta == tb:
                return "bool"
            raise KernelTypeError(f"eq compares two values of one scalar type, not {k_render(ta)} and {k_render(tb)}")
        if "and" in e:
            if infer(e["and"][0]) == "bool" and infer(e["and"][1]) == "bool":
                return "bool"
            raise KernelTypeError("and needs two bools")
        if "not" in e:
            if infer(e["not"]) == "bool":
                return "bool"
            raise KernelTypeError("not needs a bool")
        if "if" in e:
            if infer(e["if"]) != "bool":
                raise KernelTypeError("if needs a bool condition")
            tt, te = infer(e["then"]), infer(e["else"])
            if tt == te:
                return tt
            raise KernelTypeError(f"if branches differ: {k_render(tt)} and {k_render(te)}")
        if "is" in e:
            t, tag = infer(e["is"]), e["tag"]
            if isinstance(t, dict) and "opt" in t:
                if tag in ("none", "some"):
                    return "bool"
                raise KernelTypeError(f"an optional is none or some, not {tag}")
            d = by.get(t["named"]) if isinstance(t, dict) and "named" in t else None
            if d is not None and "enum" in d:
                if tag in d["cases"]:
                    return "bool"
                raise KernelTypeError(f"{t['named']} has no case {tag}")
            if d is not None and "union" in d:
                if any(c["tag"] == tag for c in d["cases"]):
                    return "bool"
                raise KernelTypeError(f"{t['named']} has no case {tag}")
            raise KernelTypeError(f"is {tag} needs an enum, union or optional, not {k_render(t)}")
        if "val" in e:
            t = infer(e["val"])
            if isinstance(t, dict) and "opt" in t:
                return t["opt"]
            raise KernelTypeError(f"val needs an optional, not {k_render(t)}")
        if "mk" in e:
            got = [(n, infer(x)) for n, x in e["fields"]]
            d, tag = by.get(e["mk"]), e["tag"]
            ok = False
            if d is not None and "record" in d:
                ok = tag == "" and k_fields_match(d["fields"], got)
            elif d is not None and "enum" in d:
                ok = tag in d["cases"] and not got
            elif d is not None and "union" in d:
                c = next((c for c in d["cases"] if c["tag"] == tag), None)
                ok = c is not None and k_fields_match(c["fields"], got)
            if ok:
                return {"named": e["mk"]}
            raise KernelTypeError(f"mk {e['mk']} {tag}: no such case, or its fields differ")
        raise KernelTypeError(f"unknown expression {e}")

    return infer(e)


def k_type_errors(k):
    """Kernel.typeErrors: why the kernel can't be printed."""
    names = [k_decl_name(d) for d in k["decls"]]
    pnames = [p["name"] for p in k["params"]]

    def ty_ok(t):
        if isinstance(t, dict):
            return t["named"] in names if "named" in t else ty_ok(t["opt"])
        return True

    field_tys = []
    for d in k["decls"]:
        if "record" in d:
            field_tys += [f["type"] for f in d["fields"]]
        if "union" in d:
            field_tys += [f["type"] for c in d["cases"] for f in c["fields"]]
    errs = [f"{n} is declared twice" for n in dict.fromkeys(n for n in names if names.count(n) > 1)]
    errs += [f"parameter {n} appears twice" for n in dict.fromkeys(n for n in pnames if pnames.count(n) > 1)]
    errs += [f"unknown type {k_render(t)}" for t in field_tys + [p["type"] for p in k["params"]] + [k["result"]] if not ty_ok(t)]
    if "shell" in k:
        steps = k["shell"]["steps"]
        errs += [f"unknown shell step {st['step']}" for st in steps if st["step"] not in ("lock", "read", "decide", "write", "unlock")]
        if sum(st["step"] == "decide" for st in steps) != 1:
            errs.append("a shell calls the kernel (decide) exactly once")
    try:
        t = k_infer(k["decls"], k["params"], k["body"])
        if t != k["result"]:
            errs.append(f"the body is {k_render(t)}, not {k_render(k['result'])}")
    except KernelTypeError as e:
        errs.append(str(e))
    return errs


# --- specs (Tribrach.Spec) -------------------------------------------------

SPEC_WS = " \t\n\r"


def spec_normalize(s):
    return " ".join(p for p in re.split("[ \t\n\r]", s) if p)


def spec_stamp(text):
    h = 0xCBF29CE484222325
    for b in spec_normalize(text).encode("utf-8"):
        h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return f"{h:016x}"


def _upper(c):
    return "A" <= c <= "Z"


def _digit(c):
    return "0" <= c <= "9"


def spec_is_id(s):
    parts = s.split("-")
    return (len(parts) >= 2 and all(p and all(_upper(c) or _digit(c) for c in p) for p in parts[:-1])
            and _upper(s[0]) and re.fullmatch(r"[0-9]+[a-z]*", parts[-1]) is not None)


def spec_requirement_line(t):
    if not (t.startswith("- ") or t.startswith("* ")):
        return None
    rest = t[2:].strip(SPEC_WS)
    if not rest.startswith("**"):
        return None
    rest = rest[2:]
    end = rest.find("**")
    if end < 0:
        return None
    inner, after = rest[:end], rest[end + 2:]
    if inner.endswith(":"):
        ident, text = inner[:-1], after
    else:
        a = after.strip(SPEC_WS)
        if not a.startswith(":"):
            return None
        ident, text = inner, a[1:]
    text = text.strip(SPEC_WS)
    if not spec_is_id(ident) or not text:
        return None
    return ident, text


def spec_scenario_line(t):
    m = re.match(r"([0-9]+)\. (.*)$", t, re.S)
    if not m:
        return None
    text = m.group(2).strip(SPEC_WS)
    return (int(m.group(1)), text) if "**Given**" in text else None


def spec_story(t):
    rest = t.lstrip("#")
    if len(rest) == len(t):
        return None
    m = re.match(r"User Story ([0-9]+)", rest.strip(SPEC_WS))
    return int(m.group(1)) if m else None


def spec_read(md):
    """Tribrach.Spec.read: requirements in order of appearance."""
    story, fence, comment, found = None, False, False, []
    for line in md.split("\n"):
        t = line.strip(SPEC_WS)
        if comment:
            comment = "-->" not in t
        elif t.startswith("```") or t.startswith("~~~"):
            fence = not fence
        elif fence:
            pass
        elif t.startswith("<!--"):
            comment = "-->" not in t
        elif t.startswith("#"):
            story = spec_story(t)
        else:
            r = spec_requirement_line(t)
            if r:
                found.append({"id": r[0], "text": r[1]})
            elif story is not None:
                sc = spec_scenario_line(t)
                if sc:
                    found.append({"id": f"US{story}-AS{sc[0]}", "text": sc[1]})
    for r in found:
        r["stamp"] = spec_stamp(r["text"])
        r["unclear"] = "[NEEDS CLARIFICATION" in r["text"]
    return found


def spec_duplicates(reqs):
    ids = [r["id"] for r in reqs]
    out = []
    for i in ids:
        if ids.count(i) > 1 and i not in out:
            out.append(i)
    return out


def spec_check(reqs, rules, not_rules, path):
    """Tribrach.Spec.check, as tribrach.spec-check.v1."""
    lines = []
    for r in reqs:
        stating = [x for x in rules if any(ref["id"] == r["id"] for ref in x["requirements"])]
        stale = []
        for x in stating:
            for ref in x["requirements"]:
                if ref["id"] == r["id"] and ref["stamp"] != r["stamp"] and ref["stamp"] not in stale:
                    stale.append(ref["stamp"])
        line = {"id": r["id"], "text": r["text"], "stamp": r["stamp"], "rules": [x["rule"] for x in stating]}
        nr = next((n for n in not_rules if n["id"] == r["id"]), None)
        if nr:
            line["status"], line["why"] = "not-a-rule", nr["why"]
        elif r["unclear"]:
            line["status"] = "unclear"
        elif stale:
            line["status"], line["was"] = "drifted", stale
        else:
            line["status"] = "current" if stating else "uncovered"
        lines.append(line)
    orphans = [{"rule": x["rule"], "id": ref["id"]} for x in rules for ref in x["requirements"]
               if not any(r["id"] == ref["id"] for r in reqs)]
    dups = spec_duplicates(reqs)
    ok = all(l["status"] in ("current", "not-a-rule") for l in lines) and not orphans and not dups
    return {"format": "tribrach.spec-check.v1", "spec": path, "ok": ok, "requirements": lines,
            "orphans": orphans, "duplicates": dups}


def report(label, got, want):
    ok = got == want
    print(f"{'ok  ' if ok else 'FAIL'} {label}")
    if not ok:
        print(f"     want {json.dumps(want)}\n     got  {json.dumps(got)}")
    return not ok


def main():
    failed = False
    ann = json.loads((CASES / "annotations.json").read_text())
    for c in ann["cases"]:
        failed |= report(f"annotations: {c['line']!r}", parse_annotation(c["line"]), c["expect"])
    gd = json.loads((CASES / "guards.json").read_text())
    for c in gd["cases"]:
        failed |= report(f"guards: {c['id']}", guards(c["functions"]), c["expect"])
    cg = json.loads((CASES / "calls.json").read_text())
    for c in cg["cases"]:
        failed |= report(f"calls: {c['id']}", calls_findings(c["calls"]), c["expect"])
    dr = json.loads((CASES / "drift.json").read_text())
    for c in dr["cases"]:
        failed |= report(f"drift: {c['id']}", drift(dr["owner"], c["manifest"], c["host"]), c["expect"])
    rp = json.loads((CASES / "replay.json").read_text())
    failed |= report("replay: counter", replay(rp["vectors"], rp["host"]), rp["expect"])
    pt = json.loads((CASES / "patterns.json").read_text())
    for c in pt["cases"]:
        for want, key in ((True, "accept"), (False, "reject")):
            for s in c[key]:
                label = f"patterns: {c['name']} {key}s {s!r}"
                cal = not c.get("calendar") or calendar_ok(s)
                failed |= report(label + " (regex)", matches(c["regex"], s) and cal, want)
                failed |= report(label + " (tree)", pattern_matches(c, s), want)
    global INSTANT, DECIMAL
    INSTANT = next(c["regex"] for c in pt["cases"] if c["name"] == "instant")
    DECIMAL = next(c["regex"] for c in pt["cases"] if c["name"] == "decimal")
    wr = json.loads((CASES / "wire.json").read_text())
    for c in wr["cases"]:
        want = {k: c[k] for k in ("output", "error") if k in c}
        failed |= report(f"wire: {c['id']}", wire(c["schema"], c["input"]), want)
    tb = json.loads((CASES / "tables.json").read_text())
    patterns = {c["name"]: c for c in pt["cases"]}
    for c in tb["cases"]:
        failed |= report(f"tables: {c['id']}", run_tables(tb, c, patterns), c["outcome"])
    ev = json.loads((CASES / "evidence.json").read_text())
    failed |= report("evidence: levels", ev["levels"], LEVELS)
    for c in ev["combine"]:
        got = {"pieces": c["pieces"], "best": level_best(c["pieces"]), "all": level_all(c["pieces"])}
        failed |= report(f"evidence: combine {c['pieces']}", got, c)
    for c in ev["reports"]:
        failed |= report(f"evidence: {c['id']}", evidence_expect(c["report"]), c["expect"])
        failed |= report(f"evidence: {c['id']} level field", c["report"]["level"], c["expect"]["level"])
    for c in ev["diffs"]:
        failed |= report(f"evidence: diff {c['id']}", evidence_diff(c["base"], c["head"]), c["expect"])
    rules = ev["owners"]["file"]["rules"]
    for c in ev["owners"]["lookups"]:
        failed |= report(f"evidence: owners of {c['contract']}", owners_of(rules, c["contract"]), c["owners"])
    for name in ("ownedDiff", "ownedKeyed"):
        od = ev[name]
        failed |= report(f"evidence: {name}", evidence_diff(od["base"], od["head"], rules), od["expect"])
    sf = json.loads((CASES / "store-facets.json").read_text())
    fs = sf["facets"]
    failed |= report("store-facets: issues", facet_issues(sf["issues"]["facets"]), sf["issues"]["expect"])
    failed |= report("store-facets: no issues in the cases' facets", facet_issues(fs), [])
    for c in sf["classify"]:
        failed |= report(f"store-facets: classify {c['statement']!r}", facet_classify(fs, c["store"], c["major"], c["statement"]), c["expect"])
    for c in sf["imports"]:
        l = next(x for x in fs["linters"] if x["tool"] == c["tool"])
        failed |= report(f"store-facets: import {c['id']}", facet_import(fs, l, c["version"], c["files"], c["report"]), c["expect"])
    sp = json.loads((CASES / "store-plan.json").read_text())
    for c in sp["runs"]:
        outcomes, claim = plan_run(sp["plan"], c["run"])
        failed |= report(f"store-plan: {c['id']} outcomes", outcomes, c["outcomes"])
        failed |= report(f"store-plan: {c['id']} claim", claim, c["claim"])
    sd = json.loads((CASES / "store-dialect.json").read_text())
    by_name = {t["name"]: t for t in sd["tables"]}
    for d, i in zip(sd["dialects"], sd["issues"]):
        failed |= report(f"store-dialect: issues {d['id']}", dialect_issues(d), i["issues"])
    for c in sd["render"]:
        failed |= report(f"store-dialect: render {c['id']}", render(c["dialect"], [by_name[n] for n in c["tables"]]), c["expect"])
    rf = sd["refusals"]
    d = next(x for x in sd["dialects"] if x["id"] == rf["dialect"])
    rendered = next(c for c in sd["render"] if c["id"] == rf["render"])["expect"]
    for c in rf["cases"]:
        failed |= report(f"store-dialect: refusal {c['id']}", dialect_refusal(d, rendered, c["op"], c["code"], c["name"]), c["expect"])
    for path in (CASES / "fill.json", ROOT / "examples" / "parking-postgres" / "exported" / "parking.fills.json"):
        fl = json.loads(path.read_text())
        for fs in fl["fills"]:
            for c in fs["cases"]:
                got = fill_outcome(fs, c["row"], patterns)
                failed |= report(f"fill: {path.name} {fs['id']} {c['id']}", got, c["outcome"])
                want = {"accepts": True, "fails": []} if "accepts" in c["expect"] else {"accepts": False, "fails": c["expect"]["refuses"]}
                failed |= report(f"fill: {path.name} {fs['id']} {c['id']} meets its expectation", got["new"], want)
    fd = json.loads((CASES / "findings.json").read_text())
    for i, c in enumerate(fd["verdicts"]):
        f = {"kind": c["kind"], "level": c["level"], "without": c["without"],
             "assumptions": [{"state": st} for st in c["assumptions"]]}
        failed |= report(f"findings: verdict {i}", finding_verdict(f, c["count"]), c["verdict"])
    counts = {c["finding"]: c for c in fd["counts"]["counts"]}
    failed |= report("findings: verdicts on one database",
                     {f["id"]: finding_verdict(f, counts.get(f["id"])) for f in fd["findings"]["findings"]}, fd["expect"])
    for path in (ROOT / "examples" / "parking-postgres" / "exported" / "parking.findings.json",):
        for f in json.loads(path.read_text())["findings"] + fd["findings"]["findings"]:
            failed |= report(f"findings: {f['id']} with no count", finding_verdict(f, None), f["verdict"])
    rd = json.loads((CASES / "readiness.json").read_text())
    for c in rd["cases"]:
        failed |= report(f"readiness: {c['id']}", readiness(c["spec"], c["reports"]), c["expect"])
    kn = json.loads((CASES / "kernels.json").read_text())
    for k in kn["kernels"] + [json.loads(p.read_text()) for p in sorted((ROOT / "examples").glob("*/exported/kernels/*.json"))]:
        failed |= report(f"kernels: {k['id']} is well formed", k_type_errors(k), [])
        failed |= report(f"kernels: {k['id']} gives each case's output ({len(k['cases'])} cases)", k_disagreements(k), [])
    for c in kn["malformed"]:
        failed |= report(f"kernels: malformed {c['id']}", k_type_errors(c["kernel"]), c["errors"])
    sc = json.loads((CASES / "spec.json").read_text())
    for c in sc["stamps"]:
        failed |= report(f"spec: stamp {c['text']!r}", spec_stamp(c["text"]), c["stamp"])
    for c in sc["specs"]:
        got = spec_read(c["markdown"])
        failed |= report(f"spec: read {c['id']}", got, c["requirements"])
        failed |= report(f"spec: duplicates in {c['id']}", spec_duplicates(got), c["duplicates"])
    for c in sc["checks"]:
        failed |= report(f"spec: check {c['id']}", spec_check(spec_read(sc["spec"]), c["rules"], c["notRules"], "spec.md"), c["expect"])
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
