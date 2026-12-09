module

import Silmaril.Apps.Jq.Thms
meta import Silmaril.Apps.Jq.Defs

/-!
# Concrete `jq` 1.8.1 CLI-to-Query Bridge: end-to-end CLI tests

Exercises `Silmaril.Apps.Jq.exec` across pipes, commas, iteration, selection, object/array
construction, named & positional CLI arguments (`--arg`, `--argjson`, `--rawfile`, `--slurpfile`,
`--args`, `--jsonargs`, `$ARGS`, `$JQ_BUILD_CONFIGURATION`), output prefixes before runtime
errors, `try`/`catch`, compile/parse errors (exit `3`), runtime errors (exit `5`), `-e` exit
statuses (`0`/`1`/`4`), `--stream`, and `--seq`. Expected results were cross-checked against the
official pinned `jq-1.8.1` release binary.
-/

namespace Silmaril.Apps.Jq.Examples

open Silmaril.Cli
open Silmaril.Cli.Jq

private def dotConv : PathConv := fun p => some ⟨".", [p]⟩

private def runJq (args : List String) (stdinStr : String := "") (fs : Fs := Fs.empty)
    (cfg : String := "silmaril-test") : Silmaril.Cli.Jq.Outcome :=
  Silmaril.Apps.Jq.exec TtyCtx.pipes dotConv { args := args, stdin := utf8 stdinStr, fs := fs } cfg

private def outText (r : Silmaril.Cli.Jq.Outcome) : Option String :=
  String.fromUTF8? ⟨r.stdout.toArray⟩

/-! ## Pipes, commas, iteration, selection, map, and object construction -/

#guard
  let r := runJq ["-c", ".xs[] | select(. > 2)"] "{\"xs\":[1,2,3,4]}"
  (outText r, r.exit) == (some "3\n4\n", 0)

#guard
  let r := runJq ["-c", ".a, .b | . + 10"] "{\"a\":1,\"b\":2}"
  (outText r, r.exit) == (some "11\n12\n", 0)

#guard
  let r := runJq ["-c", "map({v: ., dbl: (. * 2)})"] "[1,2,3]"
  -- Note: Lean.Json.obj stores keys in Ord String sorted order (`dbl` before `v`).
  (outText r, r.exit) == (some "[{\"dbl\":2,\"v\":1},{\"dbl\":4,\"v\":2},{\"dbl\":6,\"v\":3}]\n", 0)

/-! ## Named & positional CLI arguments (`--arg`, `--argjson`, `--args`, `--jsonargs`, `$ARGS`) -/

#guard
  let r := runJq ["-c", "--arg", "k", "hi", "--argjson", "n", "7", "{k: $k, n: ($n + 1)}"] "{}"
  (outText r, r.exit) == (some "{\"k\":\"hi\",\"n\":8}\n", 0)

#guard
  let r := runJq ["-c", "--arg", "x", "a", "--args", "$ARGS", "p1", "p2"] "null"
  (outText r, r.exit) == (some "{\"named\":{\"x\":\"a\"},\"positional\":[\"p1\",\"p2\"]}\n", 0)

#guard
  let r := runJq ["-c", "--jsonargs", "$ARGS.positional", "1", "true"] "null"
  (outText r, r.exit) == (some "[1,true]\n", 0)

-- `$ARGS` overrides `--arg ARGS ...` while keeping `"ARGS"` inside `$ARGS.named` (jq 1.8.1 main.c).
#guard
  let r := runJq ["-c", "--arg", "ARGS", "custom", "$ARGS"] "null"
  (outText r, r.exit) == (some "{\"named\":{\"ARGS\":\"custom\"},\"positional\":[]}\n", 0)

-- Default `$JQ_BUILD_CONFIGURATION` vs. user override via `--arg JQ_BUILD_CONFIGURATION ...`.
#guard
  let r := runJq ["-r", "$JQ_BUILD_CONFIGURATION"] "null"
  (outText r, r.exit) == (some "silmaril-test\n", 0)

#guard
  let r := runJq ["-r", "--arg", "JQ_BUILD_CONFIGURATION", "override", "$JQ_BUILD_CONFIGURATION"] "null"
  (outText r, r.exit) == (some "override\n", 0)

-- `--rawfile` and `--slurpfile` bindings.
#guard
  let fs := Fs.ofList [(⟨".", ["s.json"]⟩, utf8 "1 2 3"), (⟨".", ["r.txt"]⟩, utf8 "hi")]
  let r := runJq ["-c", "--slurpfile", "xs", "s.json", "--rawfile", "t", "r.txt", "{t: $t, n: ($xs | length)}"] "null" fs
  (outText r, r.exit) == (some "{\"n\":3,\"t\":\"hi\"}\n", 0)

/-! ## Output prefix before runtime errors, `try`/`catch`, and compile errors -/

-- Outputs emitted before a runtime error are preserved on stdout, and CLI exits 5.
#guard
  let r := runJq ["-c", "1, 2, error(\"boom\"), 3"] "null"
  (outText r, r.exit) == (some "1\n2\n", 5)

#guard
  let r := runJq ["-c", "try (1, error(\"boom\")) catch (\"caught:\" + .)"] "null"
  (outText r, r.exit) == (some "1\n\"caught:boom\"\n", 0)

-- Parse/syntax error and unsupported core construct both yield CLI exit 3.
#guard (runJq ["-c", "1 +"] "null").exit == 3
#guard (runJq ["-c", "module {}; ."] "null").exit == 3

/-! ## Exit status (`-e`), `--stream`, and `--seq` with real query filters -/

#guard
  let r := runJq ["-e", "-c", "select(. > 1)"] "2 0"
  (outText r, r.exit) == (some "2\n", 0)

#guard
  let r := runJq ["-e", "-c", ".a"] "{\"a\":false}"
  (outText r, r.exit) == (some "false\n", 1)

#guard
  let r := runJq ["-e", "-c", ".[] | select(. > 5)"] "[1,2]"
  (outText r, r.exit) == (some "", 4)

#guard
  let r := runJq ["--stream", "-c", "select(length == 2)"] "{\"a\":1,\"b\":[]}"
  (outText r, r.exit) == (some "[[\"a\"],1]\n[[\"b\"],[]]\n", 0)

#guard
  let rs := String.ofList [Char.ofNat 0x1e]
  let r := runJq ["--seq", "-c", ".a + 1"] (rs ++ "bad\n" ++ rs ++ "{\"a\":41}\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "42\n"), false, 0)

/-! ## Stream pull (`input` / `inputs`) via `runFilterStream` (cross-checked against pinned `jq-1.8.1`) -/

#guard
  let r := runJq ["-n", "-c", "[inputs]"] "1\n2\n3\n"
  (outText r, r.exit) == (some "[1,2,3]\n", 0)

#guard
  let r := runJq ["-n", "-c", "inputs"] "1 2 3\n"
  (outText r, r.exit) == (some "1\n2\n3\n", 0)

#guard
  let r := runJq ["-n", "-c", "input, input"] "1\n2\n3\n"
  (outText r, r.exit) == (some "1\n2\n", 0)

-- `-n input` on empty stdin raises runtime error exit 5 (`cli.stream.n_input_eof`).
#guard
  let r := runJq ["-n", "-c", "input"] ""
  (outText r, r.stderr.isEmpty, r.exit) == (some "", false, 5)

-- Raw lines (`-n -R`), raw slurp (`-n -Rs`), and JSON slurp (`-n -s`) pull modes.
#guard
  let r := runJq ["-n", "-R", "-c", "inputs"] "x\ny\n"
  (outText r, r.exit) == (some "\"x\"\n\"y\"\n", 0)

#guard
  let r := runJq ["-n", "-R", "-s", "-c", "[inputs]"] "a\nb\n"
  (outText r, r.exit) == (some "[\"a\\nb\\n\"]\n", 0)

#guard
  let r := runJq ["-n", "-s", "-c", "[inputs]"] "1\n2\n"
  (outText r, r.exit) == (some "[[1,2]]\n", 0)

-- Non-`-n` top-level consumption sharing cursor with manual `input` pulls.
#guard
  let r := runJq ["-c", "[., input]"] "1\n2\n3\n4\n"
  (outText r, r.exit) == (some "[1,2]\n[3,4]\n", 0)

-- Odd count under `[., input]`: emits `[1,2]` then fails with exit 5 on EOF.
#guard
  let r := runJq ["-c", "[., input]"] "1\n2\n3\n"
  (outText r, r.stderr.isEmpty, r.exit) == (some "[1,2]\n", false, 5)

-- `-e` exit status with `input`/`inputs`: empty yields 4, falsy yields 1.
#guard
  let r := runJq ["-n", "-e", "-c", "inputs"] ""
  (outText r, r.exit) == (some "", 4)

#guard
  let r := runJq ["-n", "-e", "-c", "input"] "false\n"
  (outText r, r.exit) == (some "false\n", 1)

-- Unpulled invalid JSON stdin under `-n` is ignored when filter does not call `input`/`inputs`.
#guard
  let r := runJq ["-n", "-c", "1 + 2"] "INVALID"
  (outText r, r.exit) == (some "3\n", 0)

-- Multi-file shared cursor under both `-n` and non-`-n`.
#guard
  let fs := Fs.ofList [(⟨".", ["f1.json"]⟩, utf8 "1\n2\n"), (⟨".", ["f2.json"]⟩, utf8 "3\n4\n")]
  let r1 := runJq ["-n", "-c", "[inputs]", "f1.json", "f2.json"] "" fs
  let r2 := runJq ["-c", "[., input]", "f1.json", "f2.json"] "" fs
  (outText r1, r1.exit, outText r2, r2.exit) ==
    (some "[1,2,3,4]\n", 0, some "[1,2]\n[3,4]\n", 0)

-- Non-pulling `-n` filters preserve lazy behavior: never open missing files or decode invalid UTF-8 stdin.
#guard
  let r := runJq ["-n", "-c", "1 + 2", "missing.json"] ""
  (outText r, r.exit) == (some "3\n", 0)

#guard
  let r := exec TtyCtx.pipes dotConv
    { args := ["-n", "-R", "-c", "1 + 2"], stdin := [0xff, 0xfe, 0x0a], fs := Fs.empty }
    "silmaril-test"
  (outText r, r.exit) == (some "3\n", 0)

#guard
  let r := runJq ["-n", "-c", "def f: . + 1; f", "missing.json"] ""
  (outText r, r.exit) == (some "1\n", 0)

-- Conservative over user `def`s that pull: opens file (exit 2 on missing) and pulls via filter param.
#guard
  let r := runJq ["-n", "-c", "def f: input; f", "missing.json"] ""
  r.exit == 2

#guard
  let r := runJq ["-n", "-c", "def g(h): h; g(inputs)"] "1 2\n"
  (outText r, r.exit) == (some "1\n2\n", 0)

end Silmaril.Apps.Jq.Examples
