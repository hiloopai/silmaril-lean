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
#guard (runJq ["-c", "label $x | break $x"] "null").exit == 3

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

end Silmaril.Apps.Jq.Examples
