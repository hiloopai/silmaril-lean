"""`tests/wax-full/text/portable.py`: when portable WAT counts as upstream's plain WAT
with F1 applied (the type section hoisted, implicit function types added), and when not."""
import importlib.util
import pathlib
import unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "wax_text_portable", HERE.parent / "tests" / "wax-full" / "text" / "portable.py")
portable = importlib.util.module_from_spec(spec)
spec.loader.exec_module(portable)

UP = """;; a source comment
(tag $e (param i32))
(func $f (param i32)
  local.get 0
)
(type $t (struct (field $s "a(b")))
"""
F1 = """(type $t (struct (field $s "a(b")))
(type (func (param i32)))
(tag $e (param i32))
(func $f (param i32)
  local.get 0
)
"""


class SameUpToF1(unittest.TestCase):
    def test_hoisted_and_added(self):
        self.assertTrue(portable.same_up_to_f1(F1, UP))

    def test_named_module(self):
        wrap = lambda t: "(module $m\n" + "".join("  " + l + "\n" for l in t.splitlines()) + ")\n"
        self.assertTrue(portable.same_up_to_f1(wrap(F1), wrap(UP)))
        self.assertFalse(portable.same_up_to_f1(wrap(F1).replace("$m", "$n", 1), wrap(UP)))

    def test_nothing_added_already_hoisted(self):
        t = "(type $t (func))\n(func $f (type $t))\n"
        self.assertTrue(portable.same_up_to_f1(t, t))

    def test_added_before_explicit_fails(self):
        bad = F1.replace('(type $t (struct (field $s "a(b")))\n(type (func (param i32)))\n',
                         '(type (func (param i32)))\n(type $t (struct (field $s "a(b")))\n')
        self.assertFalse(portable.same_up_to_f1(bad, UP))

    def test_not_hoisted_fails(self):
        self.assertFalse(portable.same_up_to_f1(UP, UP.replace("(type $t", "(type $u")))
        bad = F1.replace("(type (func (param i32)))\n", "") + "(type (func (param i32)))\n"
        self.assertFalse(portable.same_up_to_f1(bad, UP))

    def test_added_named_or_non_func_fails(self):
        self.assertFalse(portable.same_up_to_f1(F1.replace("(type (func", "(type $x (func"), UP))
        self.assertFalse(portable.same_up_to_f1(F1.replace("(type (func (param i32)))",
                                                           "(type (struct))"), UP))

    def test_other_change_fails(self):
        self.assertFalse(portable.same_up_to_f1(F1.replace("local.get 0", "local.get 1"), UP))
        self.assertFalse(portable.same_up_to_f1(F1.replace("(tag $e (param i32))\n", ""), UP))
        swapped = F1.replace('(tag $e (param i32))\n(func $f (param i32)\n  local.get 0\n)\n',
                             '(func $f (param i32)\n  local.get 0\n)\n(tag $e (param i32))\n')
        self.assertFalse(portable.same_up_to_f1(swapped, UP))

    def test_collapsed_whitespace(self):
        up = "(module\n  $m\n  (tag $e (param i32))\n  (func $f (param i32))\n)\n"
        cand = "(module $m\n  (type (func (param i32)))\n  (tag $e (param i32))\n  (func $f (param i32))\n)\n"
        self.assertFalse(portable.same_up_to_f1(cand, up))
        self.assertTrue(portable.same_up_to_f1(cand, up, collapse=True))
        self.assertFalse(portable.same_up_to_f1(cand.replace("$f", "$g"), up, collapse=True))

    def test_unbalanced_is_not_same(self):
        self.assertFalse(portable.same_up_to_f1(F1 + "(", UP))

    def test_bare_text_outside_forms(self):
        """Junk at the top level, or between a module's fields, is never skipped."""
        wrap = lambda t: "(module $m\n" + "".join("  " + l + "\n" for l in t.splitlines()) + ")\n"
        self.assertTrue(portable.same_up_to_f1(wrap(F1), wrap(UP)))
        self.assertFalse(portable.same_up_to_f1("junk\n" + F1, UP))
        self.assertFalse(portable.same_up_to_f1(F1 + "junk\n", UP))
        self.assertFalse(portable.same_up_to_f1(F1.replace("(tag", "nop (tag", 1), UP))
        self.assertFalse(portable.same_up_to_f1(F1 + '"str"\n', UP))
        self.assertFalse(portable.same_up_to_f1(F1 + ")\n", UP))
        self.assertFalse(portable.same_up_to_f1(wrap(F1).replace("(tag", "junk (tag", 1), wrap(UP)))
        self.assertFalse(portable.same_up_to_f1(UP, "junk\n" + UP))
        self.assertTrue(portable.same_up_to_f1(F1.replace("(tag", "  \t(tag", 1), UP))


if __name__ == "__main__":
    unittest.main()
