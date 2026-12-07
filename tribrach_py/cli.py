"""`tribrach-py calls [--root DIR] [--out PATH] [--check] [FILE ...]`.

Writes the project's tribrach.calls.v1 call graph. With --check it applies
core's checker (tools/conformance.py at CORE_REV, vendored unchanged in
tribrach_py/_core) and prints one TRP line per finding; it exits 1 when a
finding fails the check.
"""
import argparse
import json
from pathlib import Path
import sys

from ._core import conformance
from .extract import extract

SKIP = {".git", ".venv", "venv", "__pycache__", "node_modules", ".tox", ".mypy_cache", "build", "dist"}


def python_files(root):
    out = []
    for p in sorted(Path(root).rglob("*.py")):
        if not any(part in SKIP or part.startswith(".") for part in p.relative_to(root).parts[:-1]):
            out.append(p)
    return out


def message(f):
    """(fails, line) for one finding, in the TRP namespace."""
    code = f["code"]
    if code == "unguarded":
        return True, (f"TRP0501 {f['caller']} calls {f['source']}, guarded by {f['lean']}, without reaching a function "
                      f"linked to {f['lean']}; fix: call the linked check on this path, or `#tribrach:exempt {f['lean']}` with a reason")
    if code == "no-predicate":
        return True, f"TRP0502 a guard names {f['lean']} but no function links it; fix: `#tribrach:link {f['lean']}` on the check"
    if code == "exempt-unused":
        return False, (f"TRP0503 warning: {f['caller']} is exempt from {f['lean']} but calls nothing it guards; "
                       f"fix: remove the exemption")
    if code == "not-followed":
        return False, (f"TRP0504 note: {f['caller']} has {f['count']} call(s) the extractor couldn't follow; "
                       f"one of them may apply the check")
    if code == "bad-annotation":
        return True, f"TRP0505 {f['function']}: can't read `#{f['text']}` ({f['error']}); fix: see the annotation grammar in core's docs"
    if code == "duplicate-id":
        return True, f"TRP0505 two functions share the id {f['function']}; fix: rename one"
    if code == "unbound-public":
        return True, (f"TRP0506 {f['function']} is public next to linked code but no rule covers it, so replay never runs it; "
                      f"fix: add `#tribrach:link <Lean name>` above it, or `#tribrach:exempt <Lean name>` naming a rule linked in {f['file']}, with a reason")
    return True, f"TRP0500 unknown finding {json.dumps(f)}"


def calls(args):
    root = Path(args.root)
    files = [Path(f) for f in args.files] if args.files else python_files(root)
    doc = extract(root, files)
    text = json.dumps(doc, indent=2) + "\n"
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
    elif not args.check:
        sys.stdout.write(text)
    if not args.check:
        return 0
    fails = False
    for f in conformance.calls_findings(doc):
        bad, line = message(f)
        fails |= bad
        print(line)
    if not fails:
        print(f"ok: every guarded path applies its rule and every public function is bound ({len(doc['functions'])} functions)")
    return 1 if fails else 0


def main(argv=None):
    p = argparse.ArgumentParser(prog="tribrach-py")
    sub = p.add_subparsers(dest="command", required=True)
    c = sub.add_parser("calls", help="write the tribrach.calls.v1 call graph; --check applies core's checker")
    c.add_argument("--root", default=".", help="project root; ids are relative to it")
    c.add_argument("--out", help="write the call graph here instead of stdout")
    c.add_argument("--check", action="store_true", help="apply core's checker and fail on findings")
    c.add_argument("files", nargs="*", help="files to read (default: every .py under --root)")
    args = p.parse_args(argv)
    return calls(args)
