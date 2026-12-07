"""A Python extractor for core's tribrach.calls.v1 format.

Reads Python source only (the standard library's ast; nothing is imported
or run) and writes each function's id, whether it is public, the
#tribrach: comment lines directly above it and the project functions it
calls directly. Calls it notices but can't resolve statically go to
`unresolved`, so precision is "static-calls".

Ids are "<path relative to the root, with forward slashes>#<qualified name>",
where the qualified name is Python's __qualname__ (Class.method,
outer.<locals>.inner).

Resolution rules:
- f()              a function defined in this module or an enclosing function,
                   a project class (its __init__), or a name imported from a project
                   module. Builtins and names imported from outside the project are
                   library calls and are left out.
- mod.f(), mod.C.m()  through `import x.y as mod`, `import x.y` or `from x import y`.
- C.m()            a project class, then its method (own class, then project bases).
- self.m(), cls.m()   inside a method: the enclosing class, then project bases.
- anything else    (a parameter or local variable, a method on a value, a call result,
                   a subscript) is recorded in `unresolved` with a reason.

Public: module-level functions in __all__ (or, with no __all__, names not
starting with "_"), and methods not starting with "_" of public module-level
classes. Nested functions are never public.
"""
import ast
import builtins
from pathlib import Path

from . import __version__

TOOL = {"name": "tribrach-py", "version": __version__}
BUILTINS = set(dir(builtins))
FUNCS = (ast.FunctionDef, ast.AsyncFunctionDef)


def module_name(rel):
    parts = list(Path(rel).with_suffix("").parts)
    if parts and parts[-1] == "__init__":
        parts = parts[:-1]
    return ".".join(parts)


class Module:
    def __init__(self, rel, source):
        self.rel = rel
        self.name = module_name(rel)
        self.is_package = Path(rel).name == "__init__.py"
        self.lines = source.splitlines()
        self.tree = ast.parse(source, filename=rel)
        self.functions = {}  # top-level function name -> qualname
        self.classes = {}  # class name -> {"methods": {name: qualname}, "bases": [ast]}
        self.imports = {}  # bound name -> ("module", modname) | ("from", modname, attr)
        for node in self.tree.body:
            if isinstance(node, FUNCS):
                self.functions[node.name] = node.name
            elif isinstance(node, ast.ClassDef):
                self.classes[node.name] = {
                    "methods": {n.name: f"{node.name}.{n.name}" for n in node.body if isinstance(n, FUNCS)},
                    "bases": node.bases,
                }
        for node in ast.walk(self.tree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    if a.asname:
                        self.imports[a.asname] = ("module", a.name)
                    else:
                        top = a.name.split(".")[0]
                        self.imports[top] = ("module", top)
            elif isinstance(node, ast.ImportFrom):
                base = self.resolve_relative(node.module, node.level)
                for a in node.names:
                    if a.name != "*":
                        self.imports[a.asname or a.name] = ("from", base, a.name)

    def resolve_relative(self, module, level):
        if not level:
            return module or ""
        package = self.name.split(".") if self.is_package else self.name.split(".")[:-1]
        package = package[: len(package) - (level - 1)] if level > 1 else package
        return ".".join([*package, *([module] if module else [])])


class Project:
    def __init__(self, root, files):
        self.root = Path(root)
        self.modules = {}
        for f in files:
            rel = Path(f).resolve().relative_to(self.root.resolve()).as_posix()
            m = Module(rel, Path(f).read_text(encoding="utf-8-sig"))
            self.modules[m.name] = m

    # targets: ("module", Module) | ("package", name) | ("class", Module, name)
    #        | ("func", id) | ("missing", name) | ("value", text) | ("unknown", name)
    #        | None (a library or builtin)
    def module_target(self, modname):
        if modname in self.modules:
            return ("module", self.modules[modname])
        if any(n.startswith(modname + ".") for n in self.modules):
            return ("package", modname)
        return None

    def member(self, target, attr):
        if target is None:
            return None
        kind = target[0]
        if kind == "package":
            return self.module_target(f"{target[1]}.{attr}")
        if kind == "module":
            m = target[1]
            if attr in m.functions:
                return ("func", f"{m.rel}#{m.functions[attr]}")
            if attr in m.classes:
                return ("class", m, attr)
            if attr in m.imports:
                return self.binding(m, attr)
            sub = self.module_target(f"{m.name}.{attr}")
            return sub if sub else ("missing", f"{m.name}.{attr}")
        if kind == "class":
            method = self.method(target[1], target[2], attr)
            return ("func", method) if method else ("missing", f"{target[2]}.{attr}")
        return None

    def binding(self, m, name):
        imp = m.imports[name]
        if imp[0] == "module":
            return self.module_target(imp[1])
        base = self.module_target(imp[1])
        if base is None:
            return None  # imported from a library
        return self.member(base, imp[2])

    def method(self, m, cls, name, seen=None):
        seen = seen or set()
        if (m.name, cls) in seen or cls not in m.classes:
            return None
        seen.add((m.name, cls))
        info = m.classes[cls]
        if name in info["methods"]:
            return f"{m.rel}#{info['methods'][name]}"
        for base in info["bases"]:
            t = self.expr_target(m, base, {}, set())
            if t and t[0] == "class":
                found = self.method(t[1], t[2], name, seen)
                if found:
                    return found
        return None

    def expr_target(self, m, node, nested, local):
        """Resolve a Name/Attribute chain to a target, without calling it."""
        if isinstance(node, ast.Name):
            n = node.id
            if n in local:
                return ("value", n)
            if n in nested:
                return ("func", nested[n])
            if n in m.functions:
                return ("func", f"{m.rel}#{m.functions[n]}")
            if n in m.classes:
                return ("class", m, n)
            if n in m.imports:
                return self.binding(m, n)
            if n in BUILTINS:
                return None
            return ("unknown", n)
        if isinstance(node, ast.Attribute):
            base = self.expr_target(m, node.value, nested, local)
            if base is None:
                return None
            if base[0] in ("module", "package", "class"):
                return self.member(base, node.attr)
            return ("value", ast.unparse(node))
        return ("value", ast.unparse(node)[:40])


def annotations_above(m, node):
    first = min([node.lineno, *(d.lineno for d in node.decorator_list)])
    out, line = [], first - 1
    while line >= 1:
        text = m.lines[line - 1].strip()
        if not text.startswith("#"):
            break
        if text[1:].startswith("tribrach:"):
            out.append({"line": line, "text": text[1:].rstrip()})
        line -= 1
    return sorted(out, key=lambda a: a["line"])


def walk_body(fn):
    """Nodes in a function's own body, not inside nested defs or classes."""
    nested = (*FUNCS, ast.ClassDef)
    todo = [n for n in fn.body if not isinstance(n, nested)]
    while todo:
        node = todo.pop()
        yield node
        for child in ast.iter_child_nodes(node):
            if not isinstance(child, nested):
                todo.append(child)


def local_names(fn):
    names = {a.arg for a in [*fn.args.posonlyargs, *fn.args.args, *fn.args.kwonlyargs]}
    if fn.args.vararg:
        names.add(fn.args.vararg.arg)
    if fn.args.kwarg:
        names.add(fn.args.kwarg.arg)
    for node in walk_body(fn):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            names.add(node.id)
    return names


def public_surface(project):
    out = []
    for m in project.modules.values():
        exported = None
        for node in m.tree.body:
            if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "__all__" for t in node.targets):
                try:
                    exported = set(ast.literal_eval(node.value))
                except ValueError:
                    exported = None

        def public(n):
            return n in exported if exported is not None else not n.startswith("_")

        for node in m.tree.body:
            if isinstance(node, FUNCS) and public(node.name):
                out.append(f"{m.rel}#{node.name}")
            elif isinstance(node, ast.ClassDef) and public(node.name):
                out += [f"{m.rel}#{node.name}.{n.name}" for n in node.body if isinstance(n, FUNCS) and not n.name.startswith("_")]
    return set(out)


def extract(root, files):
    """The tribrach.calls.v1 document for `files` (paths under `root`)."""
    project = Project(root, files)
    functions, unresolved = [], []

    def visit_function(m, fn, qual, cls, nested):
        fid = f"{m.rel}#{qual}"
        inner = {n.name: f"{m.rel}#{qual}.<locals>.{n.name}" for n in fn.body if isinstance(n, FUNCS)}
        scope = {**nested, **inner}
        local = local_names(fn) - set(inner)
        self_name = None
        if cls and fn.args.args and not any(isinstance(d, ast.Name) and d.id == "staticmethod" for d in fn.decorator_list):
            self_name = fn.args.args[0].arg
        calls = []
        for node in sorted((n for n in walk_body(fn) if isinstance(n, ast.Call)), key=lambda n: (n.lineno, n.col_offset)):
            func = node.func
            if self_name and isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name) and func.value.id == self_name:
                method = project.method(m, cls, func.attr)
                target = ("func", method) if method else ("value", f"{self_name}.{func.attr}")
            else:
                target = project.expr_target(m, func, scope, local - ({self_name} if self_name else set()))
                if target and target[0] == "value" and isinstance(func, ast.Name):
                    target = ("variable", func.id)
            if target is None:
                continue  # a library or builtin
            kind = target[0]
            reason = None
            if kind == "func":
                if target[1] not in calls:
                    calls.append(target[1])
            elif kind == "class":
                init = project.method(target[1], target[2], "__init__")
                if init and init not in calls:
                    calls.append(init)
            elif kind in ("module", "package"):
                reason = "call of a module"
            elif kind == "variable":
                reason = f"call through a variable or parameter ({target[1]})"
            elif kind == "missing":
                reason = f"name not found in project module ({target[1]})"
            elif kind == "unknown":
                reason = f"name not defined or imported ({target[1]})"
            else:
                reason = f"call on a value ({target[1]})"
            if reason:
                unresolved.append({"from": fid, "line": node.lineno, "reason": reason})
        entry = {"id": fid, "file": m.rel, "line": fn.lineno}
        notes = annotations_above(m, fn)
        if notes:
            entry["annotations"] = notes
        if calls:
            entry["calls"] = calls
        functions.append(entry)
        for n in fn.body:
            if isinstance(n, FUNCS):
                visit_function(m, n, f"{qual}.<locals>.{n.name}", None, scope)
            elif isinstance(n, ast.ClassDef):
                visit_class(m, n, f"{qual}.<locals>.{n.name}")

    def visit_class(m, node, qual):
        for n in node.body:
            if isinstance(n, FUNCS):
                visit_function(m, n, f"{qual}.{n.name}", node.name if "<locals>" not in qual else None, {})
            elif isinstance(n, ast.ClassDef):
                visit_class(m, n, f"{qual}.{n.name}")

    for m in project.modules.values():
        for node in m.tree.body:
            if isinstance(node, FUNCS):
                visit_function(m, node, node.name, None, {})
            elif isinstance(node, ast.ClassDef):
                visit_class(m, node, node.name)
    public = public_surface(project)
    for f in functions:
        f["public"] = f["id"] in public
    functions.sort(key=lambda f: (f["file"], f["line"]))
    doc = {"format": "tribrach.calls.v1", "language": "python", "tool": TOOL, "precision": "static-calls", "functions": functions}
    if unresolved:
        doc["unresolved"] = sorted(unresolved, key=lambda u: (u["from"], u["line"]))
    return doc
