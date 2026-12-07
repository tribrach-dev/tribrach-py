# tribrach-py

The Python instrument for [Tribrach](https://github.com/tribrach-dev/tribrach).
It reads Python source (never imports or runs it), writes core's
`tribrach.calls.v1` call graph, and applies core's checker to it. Standard
library only; Python 3.10+ on Linux, macOS and Windows.

```sh
pip install git+https://github.com/tribrach-dev/tribrach-py
tribrach-py calls [--root DIR] [--out PATH] [--check] [FILE ...]
```

## Annotations

Comments directly above a function (or its decorators) tie it to a Lean
definition, in core's grammar:

```python
#tribrach:link Refunds.agreedStep        # this function is the Lean definition
def decide(op, payment): ...

#tribrach:guard Refunds.agreedStep       # callers must reach a linked function
def reverse_payment(payment): ...

#tribrach:exempt Refunds.agreedStep      # deliberately not covered; say why nearby
def version(): ...
```

## What `--check` finds

The findings are core's (`tools/conformance.py`, vendored unchanged at
[CORE_REV](CORE_REV)); only the wording is this repo's.

| Code | Meaning |
|------|---------|
| TRP0501 | A function calls a `guard` function without reaching a function linked to the same Lean name |
| TRP0502 | A guard names a Lean definition no function links |
| TRP0503 | An exemption excuses nothing (a warning) |
| TRP0504 | Calls the extractor couldn't follow, on a failing path (a note) |
| TRP0505 | An annotation can't be read, or two functions share an id |
| TRP0506 | A public function sits in a file with linked code but no rule covers it |

TRP0506 is core's "every public function is bound" rule: in a file that
holds a linked function, every public function is linked itself, or exempt
from a rule linked in that file. Calling the linked function isn't enough,
because replay only runs linked functions. Public means in `__all__`, or,
with no `__all__`, a name without a leading underscore (methods of public
classes included); nested functions are never public.

## How calls are followed

Statically, so precision is `static-calls`:

- `f()`: a function in this module or an enclosing one, a project class (its
  `__init__`), or a name imported from a project module.
- `mod.f()`, `mod.C.m()`: through `import x.y as mod`, `import x.y` or
  `from x import y`.
- `C.m()`, `self.m()`, `cls.m()`: the class, then its project bases.
- Builtins and imports from outside the project are library calls and are
  left out.

Anything else (a call through a parameter or variable, a method on a value,
a call result) goes to `unresolved` with a reason. Decorators aren't
followed.

## Conformance

`python -m unittest discover -s tests` turns every case in core's
`tests/conformance/calls.json` (copied in `conformance/` at CORE_REV) into a
small Python project, extracts it, and checks the graph and the findings
equal the case's. CI also checks the vendored checker and cases match core
at CORE_REV.

To move to a newer core: copy `tools/conformance.py` to
`tribrach_py/_core/conformance.py` and `tests/conformance/calls.json` to
`conformance/`, and update `CORE_REV`.

## License

Apache-2.0. Contributions are signed off (DCO); see
[CONTRIBUTING.md](CONTRIBUTING.md).
