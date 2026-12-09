"""Classification of candidate results in tests/wax-full/text/modules.py (item 11).

Fake candidate executables stand in for a compiler: one crashes, one fails with an
unrelated error, one exits 0 without writing its output, one refuses with the expected
diagnostics, one reports `unsupported`, and one produces the reference's outputs. The
tests pin the verdict each gets, and the validation of WAX_CANDIDATE_STRICT."""
import importlib.util
import os
import pathlib
import stat
import subprocess
import tempfile
import unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "wax_text_modules", HERE.parent / "tests" / "wax-full" / "text" / "modules.py")
modules = importlib.util.module_from_spec(spec)
spec.loader.exec_module(modules)

WAT = "(func $f)\n"
PLAIN = "(func $f)\n"
WASM = b"\0asm\1\0\0\0"

# Each fake receives the reference command line: INPUT [-D ..] [-f wat [--desugar]] -o OUT.
FAKES = {
    "crash": "kill -SEGV $$",
    "typeerr": 'echo "error: type mismatch" >&2; exit 1',
    "silent": "exit 0",
    "unsupported": 'echo "unsupported (statement-level #[if])" >&2; exit 1',
    # Refuses plain and binary output with the reference's diagnostics, prints Wax WAT.
    "refuser": f'''
out=""; fmt=""; desugar=""
while [ $# -gt 0 ]; do
  case "$1" in -o) out="$2"; shift;; -f) fmt="$2"; shift;; --desugar) desugar=1;; esac; shift
done
if [ -n "$desugar" ]; then
  echo "error: A conditional annotation cannot be desugared to plain WebAssembly text." >&2; exit 1
elif [ -z "$fmt" ]; then
  echo "error: Conditional annotations cannot be emitted to the WebAssembly binary format." >&2; exit 1
else printf '%s' '{WAT}' > "$out"; fi''',
    # Writes the reference's outputs in every mode.
    "good": f'''
out=""; fmt=""
while [ $# -gt 0 ]; do
  case "$1" in -o) out="$2"; shift;; -f) fmt="$2"; shift;; esac; shift
done
if [ -z "$fmt" ]; then printf '\\000asm\\001\\000\\000\\000' > "$out"; else printf '%s' '{WAT}' > "$out"; fi''',
    # Refuses binary output with a type error instead of the binary diagnostic.
    "wrongmsg": f'''
out=""; fmt=""
while [ $# -gt 0 ]; do
  case "$1" in -o) out="$2"; shift;; -f) fmt="$2"; shift;; esac; shift
done
if [ -z "$fmt" ]; then echo "error: type mismatch" >&2; exit 1; else printf '%s' '{WAT}' > "$out"; fi''',
}


class CandidateClassification(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = pathlib.Path(self.tmp.name)
        self.ref_wasm = self.dir / "ref.wasm"
        self.ref_wasm.write_bytes(WASM)

    def tearDown(self):
        self.tmp.cleanup()

    def fake(self, name):
        exe = self.dir / name
        exe.write_text("#!/bin/sh\n" + FAKES[name] + "\n")
        exe.chmod(exe.stat().st_mode | stat.S_IEXEC)
        return str(exe)

    def verdicts(self, name, resolved):
        work = self.dir / ("work-" + name + str(resolved))
        work.mkdir()
        return dict(modules.candidate_guard(
            self.fake(name), "in.wax", [], resolved, str(work),
            modules.strip_trivia(WAT), modules.strip_trivia(PLAIN), str(self.ref_wasm)))

    def test_crash(self):
        for resolved in (True, False):
            v = self.verdicts("crash", resolved)
            self.assertEqual(set(v.values()), {"CRASHED (signal 11)"})

    def test_unrelated_failure_is_not_a_refusal(self):
        v = self.verdicts("typeerr", False)
        self.assertTrue(all(x.startswith("DIFFERS (exit 1: error: type mismatch") for x in v.values()))

    def test_missing_output(self):
        self.assertEqual(self.verdicts("silent", True),
                         {"wat": "MISSING OUTPUT", "plain": "MISSING OUTPUT",
                          "binary": "MISSING OUTPUT"})
        v = self.verdicts("silent", False)
        self.assertEqual(v["wat"], "MISSING OUTPUT")
        self.assertEqual(v["plain"], "DIFFERS (accepted where the reference refuses)")
        self.assertEqual(v["binary"], "DIFFERS (accepted where the reference refuses)")

    def test_unsupported(self):
        self.assertEqual(set(self.verdicts("unsupported", False).values()), {"unsupported"})

    def test_expected_refusals(self):
        self.assertEqual(self.verdicts("refuser", False),
                         {"wat": "same", "plain": "refused", "binary": "refused"})

    def test_refusal_needs_the_mode_diagnostic(self):
        v = self.verdicts("wrongmsg", False)
        self.assertEqual(v["binary"], "DIFFERS (exit 1: error: type mismatch)")

    def test_refusal_where_output_is_expected(self):
        v = self.verdicts("refuser", True)
        self.assertTrue(v["plain"].startswith("DIFFERS (exit 1:"))
        self.assertTrue(v["binary"].startswith("DIFFERS (exit 1:"))

    def test_same(self):
        self.assertEqual(self.verdicts("good", True),
                         {"wat": "same", "plain": "same", "binary": "same"})

    def test_refusal_ok(self):
        ok = subprocess.CompletedProcess([], 1, "", "x cannot be emitted to the WebAssembly binary format.")
        self.assertTrue(modules.refusal_ok(ok, "binary"))
        self.assertFalse(modules.refusal_ok(ok, "plain"))
        self.assertFalse(modules.refusal_ok(subprocess.CompletedProcess([], -11, "", ok.stderr), "binary"))
        self.assertFalse(modules.refusal_ok(subprocess.CompletedProcess([], 0, "", ok.stderr), "binary"))


class StrictFlag(unittest.TestCase):
    def strict(self, env):
        with mock.patch.dict(os.environ, env, clear=True):
            return modules.strict_mode()

    def test_unset(self):
        self.assertIsNone(self.strict({}))
        self.assertIsNone(self.strict({"WAX_CANDIDATE": "x"}))

    def test_valid(self):
        self.assertEqual(self.strict({"WAX_CANDIDATE": "x", "WAX_CANDIDATE_STRICT": "1"}), "1")
        self.assertEqual(self.strict({"WAX_CANDIDATE": "x", "WAX_CANDIDATE_STRICT": "all"}), "all")

    def test_rejected(self):
        for env in ({"WAX_CANDIDATE_STRICT": "all"},
                    {"WAX_CANDIDATE_STRICT": "1"},
                    {"WAX_CANDIDATE": "x", "WAX_CANDIDATE_STRICT": ""},
                    {"WAX_CANDIDATE": "x", "WAX_CANDIDATE_STRICT": "yes"}):
            with self.assertRaises(SystemExit, msg=str(env)):
                self.strict(env)


if __name__ == "__main__":
    unittest.main()
