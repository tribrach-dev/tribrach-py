"""The extractor against core's tests/conformance/calls.json (copied in
conformance/ at CORE_REV).

calls.json holds language-neutral call graphs and the findings the checker
must give. For each case this writes a small Python project whose source has
exactly that graph (functions, #tribrach: comments, direct calls, library
calls and unresolved calls), runs the extractor on it, maps ids back and
checks:

1. the extracted graph equals the case's graph (ids with multiplicity,
   public flags, annotation texts, project calls, unresolved count per
   function); and
2. core's checker on the extracted graph gives exactly the case's findings.

Cross-module calls use `from m import f`, or `import m as alias` when a name
would collide; methods are called through self within a class and through
the class elsewhere; library calls go through `json`; each unresolved call
is a call through a parameter.
"""
from collections import Counter
import json
from pathlib import Path
import tempfile
import unittest

from tribrach_py._core import conformance
from tribrach_py.extract import extract

CASES = Path(__file__).resolve().parent.parent / "conformance" / "calls.json"


def py_file(case_file):
    return Path(case_file).with_suffix(".py").as_posix()


def py_qual(case_id):
    return case_id.split("#", 1)[1].replace("::", ".")


def mod_of(file):
    return file[:-3].replace("/", ".")


def alias_of(file):
    return "m_" + mod_of(file).replace(".", "_")


def split(qual):
    return qual.split(".", 1) if "." in qual else (None, qual)


def generate(case, root):
    graph = case["calls"]
    funcs = graph["functions"]
    listed = {f["id"] for f in funcs}
    to_py = {f["id"]: f"{py_file(f['file'])}#{py_qual(f['id'])}" for f in funcs}
    unresolved = Counter(u["from"] for u in graph.get("unresolved", []))
    files = {}
    for index, f in enumerate(funcs):
        files.setdefault(py_file(f["file"]), []).append((index, f))
    for file, entries in files.items():
        imports, uses_json, body = set(), False, []
        quals = [py_qual(f["id"]) for _, f in entries]
        defined = {q for q in quals if "." not in q} | {q.split(".")[0] for q in quals if "." in q}
        current = None
        order = sorted(entries, key=lambda e: (split(py_qual(e[1]["id"]))[0] or "~", e[0]))
        for _, f in order:
            cls, name = split(py_qual(f["id"]))
            indent = "    " if cls else ""
            if cls != current:
                if cls:
                    body.append(f"\n\nclass {cls}:")
                current = cls
            lines = [""] if cls else ["", ""]
            lines += [f"{indent}#{a['text']}" for a in f.get("annotations", [])]
            params = (["self"] if cls else []) + [f"cb{i}=None" for i in range(unresolved[f["id"]])]
            lines.append(f"{indent}def {name}({', '.join(params)}):")
            stmts = []
            for callee in f.get("calls", []):
                if callee not in listed:
                    uses_json = True
                    stmts.append("json.dumps(1)")
                    continue
                tfile, tqual = to_py[callee].split("#")
                tcls, tname = split(tqual)
                if tfile == file:
                    if tcls and tcls == cls:
                        stmts.append(f"self.{tname}()")
                    elif tcls:
                        stmts.append(f"{tcls}.{tname}(None)")
                    else:
                        stmts.append(f"{tname}()")
                else:
                    head = tcls or tname
                    if head in defined or any(i[0] == "from" and i[2] == head and i[1] != tfile for i in imports):
                        imports.add(("alias", tfile, head))
                        prefix = alias_of(tfile)
                        stmts.append(f"{prefix}.{tcls}.{tname}(None)" if tcls else f"{prefix}.{tname}()")
                    else:
                        imports.add(("from", tfile, head))
                        stmts.append(f"{tcls}.{tname}(None)" if tcls else f"{tname}()")
            stmts += [f"cb{i}()" for i in range(unresolved[f["id"]])]
            lines += [f"{indent}    {s}" for s in (stmts or ["return None"])]
            body.append("\n".join(lines))
        head = ["import json"] if uses_json else []
        flags = [(py_qual(f["id"]), f.get("public")) for _, f in entries]
        if any(p is not None for _, p in flags):
            head.append(f"__all__ = {sorted({q.split('.')[0] for q, p in flags if p})!r}")
        for kind, tfile, name in sorted(imports):
            head.append(f"import {mod_of(tfile)} as {alias_of(tfile)}" if kind == "alias" else f"from {mod_of(tfile)} import {name}")
        path = root / file
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(head) + "\n" + "\n".join(body) + "\n", encoding="utf-8")
    return to_py, sorted(root / f for f in files)


def normalise(graph, listed):
    out = Counter()
    for f in graph["functions"]:
        out[(f["id"], f.get("public"), tuple(a["text"] for a in f.get("annotations", [])),
             tuple(sorted(c for c in f.get("calls", []) if c in listed)))] += 1
    return out


class Conformance(unittest.TestCase):
    def test_calls_cases(self):
        cases = json.loads(CASES.read_text(encoding="utf-8"))["cases"]
        self.assertGreater(len(cases), 0)
        for case in cases:
            with self.subTest(case=case["id"]), tempfile.TemporaryDirectory(prefix="tbpy-") as tmp:
                root = Path(tmp)
                to_py, files = generate(case, root)
                got = extract(root, files)
                back = {v: k for k, v in to_py.items()}
                mapped = {**got,
                          "functions": [{**f, "id": back.get(f["id"], f["id"]),
                                         "calls": [back.get(c, c) for c in f.get("calls", [])]} for f in got["functions"]],
                          "unresolved": [{**u, "from": back.get(u["from"], u["from"])} for u in got.get("unresolved", [])]}
                listed = {f["id"] for f in case["calls"]["functions"]}
                if not any("public" in f for f in case["calls"]["functions"]):
                    # The case doesn't report visibility: compare without the flag.
                    for f in mapped["functions"]:
                        f.pop("public", None)
                self.assertEqual(normalise(mapped, listed), normalise(case["calls"], listed))
                self.assertEqual(Counter(u["from"] for u in mapped["unresolved"]),
                                 Counter(u["from"] for u in case["calls"].get("unresolved", [])))
                self.assertEqual(conformance.calls_findings(mapped), case["expect"])


if __name__ == "__main__":
    unittest.main()
