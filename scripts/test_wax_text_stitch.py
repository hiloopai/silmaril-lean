"""Classification of compiler invocations in tests/wax-full/text/stitch.py (`invoke`).

Fake executables stand in for the compilers. Each case pins whether `invoke` classifies
the result (accept, reject, unsupported with its exact line) or raises `Failure`: a
signal, an undocumented exit code, a success without a newly written output (a stale
file from an earlier run included), or a candidate diagnostic that is not exactly one
`unsupported (…)` / `error: …` line on standard error."""
from contextlib import redirect_stdout
import importlib.util
import io
import os
import pathlib
import stat
import tempfile
import threading
import unittest
from unittest.mock import patch

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "wax_text_stitch", HERE.parent / "tests" / "wax-full" / "text" / "stitch.py")
stitch = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stitch)

# Each fake receives: INPUT [args…] -o OUT, OUT last.
FAKES = {
    "writes": 'for a; do out=$a; done; echo "(func)" > "$out"',
    "silent": "exit 0",
    "crash": "kill -SEGV $$",
    "usage": "echo usage >&2; exit 2",
    "unsupported": 'echo "unsupported (module): not lowered" >&2; exit 1',
    "error": 'echo "error: type mismatch" >&2; exit 1',
    "noisy": 'echo partial; echo "unsupported (module): x" >&2; exit 1',
    "twolines": 'printf "unsupported (module): x\\nmore\\n" >&2; exit 1',
    "unclassified": 'echo "warning: x" >&2; exit 1',
    "ref_reject": 'printf "Error:\\n  type mismatch\\n" >&2; exit 128',
    "ref_exit1": "exit 1",
    "bogus": 'for a; do out=$a; done; echo "(func (bogus" > "$out"',
    "invalid": 'for a; do out=$a; done; echo "(func (result i32) i64.const 1)" > "$out"',
}


class Fakes(unittest.TestCase):
    """Writes the fake executables once per test class."""

    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.TemporaryDirectory()
        cls.exe = {}
        for name, body in FAKES.items():
            path = os.path.join(cls.dir.name, name)
            with open(path, "w") as f:
                f.write("#!/bin/sh\n" + body + "\n")
            os.chmod(path, os.stat(path).st_mode | stat.S_IEXEC)
            cls.exe[name] = path
        cls.src = os.path.join(cls.dir.name, "m.wax")
        open(cls.src, "w").close()

    @classmethod
    def tearDownClass(cls):
        cls.dir.cleanup()


class InvokeTests(Fakes):
    def invoke(self, fake, candidate=True):
        with tempfile.TemporaryDirectory() as d:
            # A stale output from an earlier invocation must not count.
            with open(os.path.join(d, "o.wat"), "w") as f:
                f.write("(func $stale)\n")
            return stitch.invoke("tool", self.exe[fake], self.src, ["-f", "wat"], d, "o", candidate)

    def test_accept_reads_the_new_output(self):
        o = self.invoke("writes")
        self.assertEqual((o.kind, o.text), ("accept", "(func)\n"))

    def test_success_without_output_fails_even_with_a_stale_file(self):
        with self.assertRaisesRegex(stitch.Failure, "without writing"):
            self.invoke("silent")

    def test_signal_fails(self):
        for candidate in (True, False):
            with self.assertRaisesRegex(stitch.Failure, "signal"):
                self.invoke("crash", candidate)

    def test_candidate_exact_unsupported_line(self):
        o = self.invoke("unsupported")
        self.assertEqual((o.kind, o.line), ("unsupported", "unsupported (module): not lowered"))
        self.assertEqual(self.invoke("error").kind, "reject")

    def test_candidate_undocumented_failures(self):
        for fake in ("usage", "noisy", "twolines"):
            with self.assertRaisesRegex(stitch.Failure, "undocumented"):
                self.invoke(fake)
        with self.assertRaisesRegex(stitch.Failure, "unclassified"):
            self.invoke("unclassified")

    def test_reference_exit_codes(self):
        self.assertEqual(self.invoke("ref_reject", candidate=False).kind, "reject")
        with self.assertRaisesRegex(stitch.Failure, "undocumented exit code 1"):
            self.invoke("ref_exit1", candidate=False)


class FixtureTests(unittest.TestCase):
    def test_ordered_failures_and_coverage(self):
        second = threading.Event()

        def check(fx, variables, wax, wasm_tools, cand, report, fail, noncommuting, rejects):
            if fx == "first":
                self.assertTrue(second.wait(timeout=10))
                report("before failure")
                noncommuting.add((fx, "p=0"))
                raise stitch.Failure("bad output")
            rejects.add((fx, "q=1"))
            fail("wrong verdict")
            second.set()

        output = io.StringIO()
        with (
            patch.multiple(stitch, FIXTURES={"first": ["p"], "second": ["q"]},
                           check_fixture=check, REJECTED={}, FORM_REJECTED={}, LIMITS=[],
                           REFERENCE_NONCOMMUTING={("first", "p=0"): None},
                           EXPECT_BOTH_REJECT={("second", "q=1")}),
            patch("sys.argv", ["stitch.py", "wax", "wasm-tools", "candidate"]),
            redirect_stdout(output),
            self.assertRaises(SystemExit) as exit_status,
        ):
            stitch.main()
        self.assertEqual(exit_status.exception.code, 1)
        self.assertEqual(output.getvalue().splitlines(), [
            "before failure", "FAIL first: bad output", "FAIL wrong verdict"])


class LimitsTests(Fakes):
    """`limits` (the resource-limit fixtures) through the same invocation checks."""

    def limits(self, wax, cand, wasm_tools="/nonexistent/wasm-tools"):
        msgs = []
        stitch.limits(self.exe[wax], wasm_tools, self.exe[cand], msgs.append)
        return msgs

    def test_one_reference_call_per_limit(self):
        # A counting fake reference: one line per call, then an output.
        count = os.path.join(self.dir.name, "count")
        fake = os.path.join(self.dir.name, "counting")
        with open(fake, "w") as f:
            f.write(f'#!/bin/sh\necho x >> "{count}"\nfor a; do out=$a; done; echo "(func)" > "$out"\n')
        os.chmod(fake, 0o755)
        if os.path.exists(count):
            os.remove(count)
        msgs = []
        stitch.limits(fake, "/nonexistent/wasm-tools", self.exe["crash"], msgs.append)
        with open(count) as f:
            self.assertEqual(len(f.read().splitlines()), len(stitch.LIMITS))

    def test_crashing_candidate_fails_every_limit(self):
        msgs = self.limits("writes", "crash")
        self.assertEqual(len(msgs), len(stitch.LIMITS))
        self.assertTrue(all("signal" in m for m in msgs), msgs)

    def test_unbalanced_output_fails_without_crashing(self):
        msgs = self.limits("bogus", "bogus")
        self.assertTrue(any("conjunction13" in m and "unbalanced" in m for m in msgs), msgs)

    def test_reference_success_without_output_fails(self):
        msgs = self.limits("silent", "writes")
        self.assertEqual(len(msgs), len(stitch.LIMITS))
        self.assertTrue(all("without writing" in m for m in msgs), msgs)


class ScanTests(unittest.TestCase):
    def test_tokens_keep_order_and_drop_layout(self):
        self.assertEqual(stitch.tokens('(func $f ;; c\n  "a b")'),
                         ["(", "func", "$f", '"a b"', ")"])

    def test_stray_character_is_a_failure_not_skipped(self):
        # A bare `;` in a dead branch would vanish from every `-D` run: it must not
        # vanish from the unresolved comparison either.
        with self.assertRaisesRegex(stitch.Failure, "unscannable"):
            stitch.tokens("(@if $p (@then ; (func $f)))")
        with self.assertRaisesRegex(stitch.Failure, "unscannable"):
            stitch.parse("(func ;)")

    def test_block_comments_are_out_of_scope(self):
        with self.assertRaisesRegex(stitch.Failure, "unscannable"):
            stitch.tokens("(func (; c ;))")


class FakeWasmToolsTests(unittest.TestCase):
    """`normalize` against a fake `wasm-tools`, so it runs without the pinned binary."""

    def fake(self, print_body):
        d = self.enterContext(tempfile.TemporaryDirectory())
        path = os.path.join(d, "wasm-tools")
        with open(path, "w") as f:
            f.write("#!/bin/sh\n"
                    'case "$1" in\n'
                    '  parse) for a; do out=$a; done; printf "\\0asm" > "$out";;\n'
                    "  validate) exit 0;;\n"
                    f"  print) {print_body};;\n"
                    "esac\n")
        os.chmod(path, 0o755)
        return path, d

    def test_empty_print_is_a_failure(self):
        for body in ("exit 0", 'printf "  \\n"'):
            tool, d = self.fake(body)
            with self.assertRaisesRegex(stitch.Failure, "empty output"):
                stitch.normalize(tool, "(module)", d, "case")

    def test_nonempty_print_is_returned(self):
        tool, d = self.fake('echo "(module)"')
        self.assertEqual(stitch.normalize(tool, "(func)", d, "case"), "(module)\n")


WASM_TOOLS = os.path.join(os.environ.get("SIL_TOOLS", os.path.expanduser("~/.cache/silmaril-tools")),
                          "wasm-tools-1.262.0", "wasm-tools")


@unittest.skipUnless(os.path.isfile(WASM_TOOLS), "pinned wasm-tools not fetched")
class NormalizeTests(Fakes):
    def normalize(self, text):
        with tempfile.TemporaryDirectory() as d:
            return stitch.normalize(WASM_TOOLS, text, d, "case")

    def test_parse_failure_is_a_failure_not_a_difference(self):
        with self.assertRaisesRegex(stitch.Failure, "parse failed"):
            self.normalize("(func (bogus")

    def test_invalid_module_is_a_failure(self):
        with self.assertRaisesRegex(stitch.Failure, "validate failed"):
            self.normalize("(func (result i32) i64.const 1)")

    def test_limits_normalize_error_fails(self):
        msgs = []
        stitch.limits(self.exe["invalid"], WASM_TOOLS, self.exe["invalid"], msgs.append)
        self.assertTrue(any("conjunction13" in m and "validate failed" in m for m in msgs), msgs)

    def test_empty_is_the_empty_module(self):
        self.assertEqual(self.normalize("\n"), self.normalize("(module)"))


if __name__ == "__main__":
    unittest.main()
