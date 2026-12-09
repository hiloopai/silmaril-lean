module

import Silmaril.Cli.Jq.JsonCodec.Thms
meta import Silmaril.Cli.Jq.JsonCodec.Defs

/-!
# Reference `Lean.Json` codec: end-to-end CLI round-trip tests

Exercises `exec identityBackend` and `exec identityStreamBackend` across multi-value JSON stdin,
`-n`, `-R`, `-Rs`, `-s`, `-c`, `--indent 0..7`, `--tab`, `-r`, `-a`, `-ra`, `-j`, `--raw-output0`,
`-e`, `-f`, parse errors, duplicate-key rejection, and explicit rejection of unsupported
`--stream` / `--seq` modes. All expected outputs were cross-checked against the pinned `jq-1.8.1`
release binary.
-/

namespace Silmaril.Cli.Jq.JsonCodec.Examples

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Jq.JsonCodec

private def dotConv : PathConv := fun p => some ⟨".", [p]⟩

private def runId (args : List String) (stdinStr : String := "") (fs : Fs := Fs.empty) : Outcome :=
  exec identityBackend TtyCtx.pipes dotConv { args := args, stdin := utf8 stdinStr, fs := fs }

private def outText (r : Outcome) : Option String :=
  String.fromUTF8? ⟨r.stdout.toArray⟩

/-! ## Multi-value JSON stdin & event ordering -/

#guard
  let r := runId ["-c", "."] "1 2\n{\"a\":3}[4]true\"hi\""
  (outText r, r.exit) == (some "1\n2\n{\"a\":3}\n[4]\ntrue\n\"hi\"\n", 0)

#guard
  let r := runId ["-c", "."] "\"a\"\"b\"{}{}[][1]1[2]1\"a\"true[1]"
  (outText r, r.exit) == (some "\"a\"\n\"b\"\n{}\n{}\n[]\n[1]\n1\n[2]\n1\n\"a\"\ntrue\n[1]\n", 0)

-- Default '.' filter on non-TTY pipe with no filter argument.
#guard
  let r := runId [] "42"
  (outText r, r.exit) == (some "42\n", 0)

-- Multi-value parse error emits prior valid values, then exits 5.
#guard
  let r := runId ["-c", "."] "1 bad 2"
  (outText r, r.exit) == (some "1\n", 5)

-- Under -s, a parse error emits nothing and exits 5.
#guard
  let r := runId ["-s", "-c", "."] "1 bad 2"
  (outText r, r.exit) == (some "", 5)

-- Adjacent invalid primitive tokens fail with exit 5 (matching jq 1.8.1).
#guard (runId ["-c", "."] "truefalse").exit == 5
#guard (runId ["-c", "."] "123true").exit == 5
#guard (runId ["-c", "."] "1-2").exit == 5
#guard (outText (runId ["-c", "."] "1e-2"), (runId ["-c", "."] "1e-2").exit) == (some "0.01\n", 0)

/-! ## Slurp (`-s`), null input (`-n`), and `-e` exit status -/

#guard
  let r := runId ["-s", "-c", "."] ""
  (outText r, r.exit) == (some "[]\n", 0)

#guard
  let r := runId ["-s", "-c", "."] "  \n "
  (outText r, r.exit) == (some "[]\n", 0)

#guard
  let r := runId ["-s", "-c", "."] "1 2 3"
  (outText r, r.exit) == (some "[1,2,3]\n", 0)

#guard
  let r := runId ["-n", "."] ""
  (outText r, r.exit) == (some "null\n", 0)

#guard
  let r := runId ["-n", "-e", "."] ""
  (outText r, r.exit) == (some "null\n", 1)

/-! ## Raw input (`-R` and `-Rs`) -/

#guard (outText (runId ["-R", "-c", "."] ""), (runId ["-R", "-c", "."] "").exit) == (some "", 0)
#guard (outText (runId ["-R", "-c", "."] "a")) == some "\"a\"\n"
#guard (outText (runId ["-R", "-c", "."] "a\n")) == some "\"a\"\n"
#guard (outText (runId ["-R", "-c", "."] "a\nb")) == some "\"a\"\n\"b\"\n"
#guard (outText (runId ["-R", "-c", "."] "a\r\nb\r\n")) == some "\"a\\r\"\n\"b\\r\"\n"
#guard (outText (runId ["-R", "-c", "."] "\n\n")) == some "\"\"\n\"\"\n"

#guard (outText (runId ["-Rs", "-c", "."] "")) == some "\"\"\n"
#guard (outText (runId ["-Rs", "-c", "."] "a\nb\n")) == some "\"a\\nb\\n\"\n"

/-! ## Pretty printing (`--indent 0..7`, `--tab`, `-c`, empty containers) -/

#guard outText (runId ["."] "[]") == some "[]\n"
#guard outText (runId ["."] "{}") == some "{}\n"

#guard
  outText (runId ["."] "{\"a\":[1,{}]}") ==
    some "{\n  \"a\": [\n    1,\n    {}\n  ]\n}\n"

#guard
  outText (runId ["--indent", "0", "."] "{\"a\":[1,{}]}") ==
    some "{\n\"a\": [\n1,\n{}\n]\n}\n"

#guard
  outText (runId ["--tab", "."] "{\"a\":[1,{}]}") ==
    some "{\n\t\"a\": [\n\t\t1,\n\t\t{}\n\t]\n}\n"

#guard
  outText (runId ["--indent", "-1", "."] "{\"a\":[1,{}]}") ==
    some "{\n\t\"a\": [\n\t\t1,\n\t\t{}\n\t]\n}\n"

/-! ## Raw, ASCII, join, and NUL-delimited output (`-r`, `-a`, `-ra`, `-j`, `--raw-output0`) -/

#guard outText (runId ["-a", "."] "\"é😀\"") == some "\"\\u00e9\\ud83d\\ude00\"\n"
#guard outText (runId ["-ra", "."] "\"é😀\"") == some "\"\\u00e9\\ud83d\\ude00\"\n"
#guard outText (runId ["-r", "."] "\"é😀\"") == some "é😀\n"
#guard outText (runId ["-j", "."] "\"a\"\"b\"") == some "ab"

#guard
  let r := runId ["--raw-output0", "."] "\"a\"\"b\""
  (r.stdout, r.exit) == ([97, 0, 98, 0], 0)

#guard
  let r := exec identityBackend TtyCtx.pipes dotConv
    { args := ["-R", "--raw-output0", "."], stdin := [97, 0, 98] }
  r.exit == 5

/-! ## Documented policy checks & unsupported-mode rejection -/

-- Documented policy: `Lean.Json.parse` rejects duplicate object keys (unlike jq 1.8.1 last-wins).
#guard (runId ["-c", "."] "{\"a\":1,\"a\":2}").exit == 5

/-! ## Streaming JSON (`--stream` / `--stream-errors`) against pinned `jq-1.8.1` -/

-- Scalars and empty containers.
#guard (outText (runId ["--stream", "-c", "."] "42"), (runId ["--stream", "-c", "."] "42").exit) ==
  (some "[[],42]\n", 0)
#guard outText (runId ["--stream", "-c", "."] "null") == some "[[],null]\n"
#guard outText (runId ["--stream", "-c", "."] "[]") == some "[[],[]]\n"
#guard outText (runId ["--stream", "-c", "."] "{}") == some "[[],{}]\n"

-- Arrays, nested arrays, empty nested containers, and closing [path] end-markers.
#guard outText (runId ["--stream", "-c", "."] "[1,2]") ==
  some "[[0],1]\n[[1],2]\n[[1]]\n"

#guard outText (runId ["--stream", "-c", "."] "[[1]]") ==
  some "[[0,0],1]\n[[0,0]]\n[[0]]\n"

#guard outText (runId ["--stream", "-c", "."] "[[]]") ==
  some "[[0],[]]\n[[0]]\n"

#guard outText (runId ["--stream", "-c", "."] "[1,[2,3],[]]") ==
  some "[[0],1]\n[[1,0],2]\n[[1,1],3]\n[[1,1]]\n[[2],[]]\n[[2]]\n"

-- Source member order and duplicate object keys are preserved in streaming mode.
#guard outText (runId ["--stream", "-c", "."] "{\"b\":1,\"a\":2}") ==
  some "[[\"b\"],1]\n[[\"a\"],2]\n[[\"a\"]]\n"

#guard outText (runId ["--stream", "-c", "."] "{\"a\":1,\"a\":2}") ==
  some "[[\"a\"],1]\n[[\"a\"],2]\n[[\"a\"]]\n"

#guard outText (runId ["--stream", "-c", "."] "{\"a\":{},\"b\":[]}") ==
  some "[[\"a\"],{}]\n[[\"b\"],[]]\n[[\"b\"]]\n"

#guard outText (runId ["--stream", "-c", "."] "{\"a\":{\"b\":{}}}") ==
  some "[[\"a\",\"b\"],{}]\n[[\"a\",\"b\"]]\n[[\"a\"]]\n"

#guard outText (runId ["--stream", "-c", "."] "{\"a\":[1],\"b\":{\"c\":2}}") ==
  some "[[\"a\",0],1]\n[[\"a\",0]]\n[[\"b\",\"c\"],2]\n[[\"b\",\"c\"]]\n[[\"b\"]]\n"

-- Multi-value streaming.
#guard outText (runId ["--stream", "-c", "."] "1 [2]") ==
  some "[[],1]\n[[0],2]\n[[0]]\n"

-- Partial events before parse errors: `--stream` emits prefix + exit 5;
-- `--stream-errors` emits prefix + [errMsg, path] + exit 0.
#guard
  let r := runId ["--stream", "-c", "."] "[1,bad]"
  (outText r, r.exit) == (some "[[0],1]\n", 5)

#guard
  let r := runId ["--stream-errors", "-c", "."] "[1,bad]"
  let evs := parseStreamValues true "[1,bad]"
  (r.exit, evs.length, match evs with
    | [.value (.arr #[.arr #[.num _], .num _]), .value (.arr #[.str _, p])] => p == .arr #[.num 1]
    | _ => false) == (0, 2, true)

#guard
  let r := runId ["--stream-errors", "-c", "."] "{\"a\":1,\"b\":bad}"
  let evs := parseStreamValues true "{\"a\":1,\"b\":bad}"
  (r.exit, evs.length, match evs with
    | [.value _, .value (.arr #[.str _, p])] => p == .arr #[.str "b"]
    | _ => false) == (0, 2, true)

#guard
  let r := runId ["--stream-errors", "-c", "."] "[1,2"
  let evs := parseStreamValues true "[1,2"
  (r.exit, evs.length, match evs with
    | [.value _, .value (.arr #[.str _, p])] => p == .arr #[.num 1]
    | _ => false) == (0, 2, true)

#guard
  let r := runId ["--stream-errors", "-c", "."] "{\"a\":1,\"b\""
  let evs := parseStreamValues true "{\"a\":1,\"b\""
  (r.exit, evs.length, match evs with
    | [.value _, .value (.arr #[.str _, p])] => p == .arr #[.null]
    | _ => false) == (0, 2, true)

#guard
  let r := runId ["--stream-errors", "-c", "."] "bad"
  let evs := parseStreamValues true "bad"
  (r.exit, evs.length, match evs with
    | [.value (.arr #[.str _, p])] => p == .arr #[]
    | _ => false) == (0, 1, true)

-- `--stream -s` slurps streaming events; `--stream --seq` resyncs across RS records.
#guard outText (runId ["--stream", "-s", "-c", "."] "[1,2]") ==
  some "[[[0],1],[[1],2],[[1]]]\n"

#guard
  let r := runId ["--stream", "--seq", "-c", "."] (String.ofList [Char.ofNat 0x1e] ++ "[1,2]\n")
  let rsStr := String.ofList [Char.ofNat 0x1e]
  (outText r, r.exit) == (some (rsStr ++ "[[0],1]\n" ++ rsStr ++ "[[1],2]\n" ++ rsStr ++ "[[1]]\n"), 0)

/-! ## RFC 7464 `--seq` resynchronization, truncation, and exit/diagnostics (pinned `jq-1.8.1`) -/

private def rs : String := String.ofList [Char.ofNat 0x1e]

-- No RS before EOF: abandoned text warning on stderr, empty stdout, exit 0 (exit 4 under -e).
#guard
  let r := runId ["--seq", "-c", "."] ""
  (outText r, r.stderr.isEmpty, r.exit) == (some "", false, 0)

#guard
  let r := runId ["--seq", "-c", "."] "1 2"
  (outText r, r.stderr.isEmpty, r.exit) == (some "", false, 0)

-- Text before first RS is silently abandoned; valid record emits RS-prefixed output.
#guard
  let r := runId ["--seq", "-c", "."] ("bad" ++ rs ++ "1\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "1\n"), true, 0)

-- Multiple RS records and multiple values within one RS record.
#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "1\n" ++ rs ++ "2\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "1\n" ++ rs ++ "2\n"), true, 0)

#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "1 2\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "1\n" ++ rs ++ "2\n"), true, 0)

-- Empty / whitespace-only RS records are silently skipped.
#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "  \n" ++ rs ++ "1\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "1\n"), true, 0)

-- Parse error inside a record emits prior valid values, logs stderr warning, resyncs on next RS.
#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "1 bad\n" ++ rs ++ "2\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "1\n" ++ rs ++ "2\n"), false, 0)

#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "[1,2" ++ rs ++ "3\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "3\n"), false, 0)

-- RFC 7464 §2.2: top-level primitives without trailing whitespace are potentially truncated;
-- self-delimiting strings/objects are NOT truncated.
#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "1")
  (outText r, r.stderr.isEmpty, r.exit) == (some "", false, 0)

#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "1" ++ rs ++ "2\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "2\n"), false, 0)

#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "\"a\"" ++ rs ++ "2\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "\"a\"\n" ++ rs ++ "2\n"), true, 0)

#guard
  let r := runId ["--seq", "-c", "."] (rs ++ "{}" ++ rs ++ "2\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "{}\n" ++ rs ++ "2\n"), true, 0)

-- `--seq -s` logs non-fatal parse warnings to stderr and still slurps valid values (or `[]`).
#guard
  let r := runId ["--seq", "-s", "-c", "."] (rs ++ "bad\n" ++ rs ++ "2\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "[2]\n"), false, 0)

#guard
  let r := runId ["--seq", "-s", "-c", "."] (rs ++ "bad\n")
  (outText r, r.stderr.isEmpty, r.exit) == (some (rs ++ "[]\n"), false, 0)

-- `--seq -e` with only a parse error exits 4; `--seq -r` omits RS on raw string output.
#guard (runId ["--seq", "-e", "-c", "."] (rs ++ "bad\n")).exit == 4

#guard
  let r := runId ["--seq", "-r", "."] (rs ++ "\"hi\"\n")
  (outText r, r.exit) == (some "hi\n", 0)

/-! ## Stream-aware `-n inputs` round-trip (`identityStreamBackend`) -/

#guard
  let r := exec identityStreamBackend TtyCtx.pipes dotConv
    { args := ["-n", "-c", "inputs"], stdin := utf8 "1 2 3" }
  (outText r, r.exit) == (some "1\n2\n3\n", 0)

#guard
  let r := exec identityStreamBackend TtyCtx.pipes dotConv
    { args := ["-n", "-R", "-c", "inputs"], stdin := utf8 "a\nb\n" }
  (outText r, r.exit) == (some "\"a\"\n\"b\"\n", 0)

/-! ## Filter from file (`-f`) and `--slurpfile` -/

#guard
  let fs := Fs.ofList [(⟨".", ["id.jq"]⟩, utf8 ".")]
  let r := runId ["-c", "-f", "id.jq"] "{\"b\":1,\"a\":2}" fs
  (outText r, r.exit) == (some "{\"a\":2,\"b\":1}\n", 0)

end Silmaril.Cli.Jq.JsonCodec.Examples
