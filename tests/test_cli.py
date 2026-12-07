"""`tribrach-py calls --check` on small projects: a bound surface passes, a
new public function next to linked code fails with TRP0506, and a path that
skips the check fails with TRP0501."""
import contextlib
import io
from pathlib import Path
import tempfile
import unittest

from tribrach_py.cli import main

LINKED = "#tribrach:link Refunds.agreedStep\ndef decide(op, s):\n    return s\n\n"


def run(source):
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "refunds.py").write_text(source, encoding="utf-8")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = main(["calls", "--root", tmp, "--check"])
        return code, out.getvalue()


class Check(unittest.TestCase):
    def test_bound_surface_passes(self):
        code, out = run(LINKED + "def _helper():\n    pass\n\n#tribrach:exempt Refunds.agreedStep\ndef version():\n    return 1\n")
        self.assertEqual(code, 0, out)
        self.assertNotIn("TRP0503", out)

    def test_new_public_function_is_unbound(self):
        code, out = run(LINKED + "def refund_now(s):\n    return decide('refund', s)\n")
        self.assertEqual(code, 1, out)
        self.assertIn("TRP0506 refunds.py#refund_now", out)

    def test_all_limits_the_surface(self):
        code, out = run("__all__ = ['decide']\n" + LINKED + "def refund_now(s):\n    return decide('refund', s)\n")
        self.assertEqual(code, 0, out)

    def test_path_that_skips_the_check(self):
        source = (LINKED + "#tribrach:guard Refunds.agreedStep\ndef _reverse(s):\n    return s\n\n"
                  "#tribrach:link Refunds.agreedStep\ndef handle(s):\n    return _reverse(decide('refund', s))\n\n"
                  "def _admin(s):\n    return _reverse(s)\n")
        code, out = run(source)
        self.assertEqual(code, 1, out)
        self.assertIn("TRP0501 refunds.py#_admin", out)


if __name__ == "__main__":
    unittest.main()
