# The `jq` 1.8.1 CLI Institution Specification

`Silmaril.Cli.Jq` formalizes the `jq` 1.8.1 command-line interface (`src/main.c` at tag
`jq-1.8.1`) inside Silmaril's CLI institution (`Silmaril.Cli.Institution`). It is intentionally
decoupled from any JSON parser or `jq` query evaluator (`Silmaril.Cli` does not import
`Silmaril.Formats`): option parsing, normalization, file/stdin routing, exit codes, and
institution levels are fixed in Lean, while JSON codecs and filter execution are injected through
a pure `Backend`.

All runnable snippets below are verified in
[`Silmaril.Cli.Jq.DocExamples`](../../../Silmaril/Cli/Jq/DocExamples.lean); a broader test suite
lives in [`Silmaril.Cli.Jq.Examples`](../../../Silmaril/Cli/Jq/Examples.lean).

```sh
lake build --wfail +Silmaril.Cli.Jq.DocExamples +Silmaril.Cli.Jq.Examples +Silmaril.Cli.Jq.Thms \
  +Silmaril.Cli.Jq.JsonCodec.Thms +Silmaril.Cli.Jq.JsonCodec.Examples \
  +Silmaril.Apps.Jq.Thms +Silmaril.Apps.Jq.Examples
```

## 1. What is implemented vs. injected vs. unmodeled

| Layer | Status | Owned by | What it covers |
| --- | --- | --- | --- |
| **Lexical `argv` scanning** (`parseArgs`, `isOptish`) | Implemented | `Silmaril.Cli.Jq.Defs` / `Thms` | `jq` 1.8.1 `main.c` scan: `"-"` and `"-1"` are non-options, `"--"` ends options, short-option clusters (`-nc`, `-rS`), attached/separate `-L`, first-wins `--arg`/`--argjson`/`--rawfile`/`--slurpfile`, `--args`/`--jsonargs` mode switching, early-exit `-h`/`-V`/`--build-configuration`/`--run-tests` |
| **Option normalization & precedence** (`normalize`, `RunPlan`, `InputMode.pullMode`) | Implemented (flags only) | `Silmaril.Cli.Jq.Defs` / `Thms` | Classifies flags only (does not implement JSON/`--stream`/`--seq`/ANSI codecs): color precedence (`-M` > `-C` > non-empty `NO_COLOR` > TTY; empty `NO_COLOR=""` preserves TTY color), last-wins indentation (`-c`, `--tab`, `--indent -1..7`), `-r`/`-j`/`--raw-output0`/`-a` (`-r -a` → `.rawAscii`), `-R` overriding `--stream`/`--stream-errors`, `InputMode.pullMode` for `-n`, implicit `.` on non-TTY vs. usage error on interactive TTY |
| **CLI control flow & exit status** (`exec`, `execRunPlanWith`, `computeExitCode`, `runEventLoop`) | Implemented | `Silmaril.Cli.Jq.Defs` / `Thms` | File lookup via `PathConv` (`"-"` reads stdin), binding/positional resolution order, `--seq` non-fatal parse errors, exit codes `0`..`5` plus `halt`/`halt_error` (including `-1` / `-4`), multi-input `-e` `LastResult` tracking (empty output preserves prior truthiness), optional stream-event threading (`runFilterStream`), read-only filesystem (`o.fs = i.fs`) |
| **JSON codecs, filter compilation/eval & formatting** | **Injected (`Backend`)** | Caller | Value carrier (`Val`), JSON/raw/slurp/stream/seq input parsing, filter compilation, per-value (`runFilter`) or stream-aware (`runFilterStream`) filter execution, output formatting (including `--raw-output0` NUL rejection and `--seq` RS prefix), `$JQ_COLORS` check, `-f` filter decoding |
| **Out-of-scope CLI features** (`modelingMatrix`) | Not modeled | — | Cross-input mutable state or side effects beyond `input`/`inputs` and `stderr`, `--run-tests` execution (parsed into `Action.runTests`, exits `2` in `exec`), `--debug-dump-disasm`/`--debug-trace` output format, Windows `-b`/`wmain`, `--unbuffered` flush timing, stdout write/close refusal (handled via `Spec.orRefused`), OS/runtime hardening |

### Per-value `runFilter` vs. optional stream-aware `runFilterStream`

`Backend` exposes two filter-execution seams:

- **`runFilter : Compiled → Val → FilterOutcome Val`** (required, default when `runFilterStream = none`):
  runs once per parsed input value (or once on `B.nullVal` under `-n`) without access to later
  inputs. Backends that only implement `runFilter` therefore exclude `jq`'s `input`/`inputs`
  pull builtins.
- **`runFilterStream : Option (Compiled → Val → List (InputEvent Val) → FilterOutcome Val × List (InputEvent Val)) := none`** (optional):
  when `some f`, `runEventLoop` threads the remaining `InputEvent` stream through `f`, and under
  `-n` (`InputMode.nullInput`), `execRunPlanWith` opens `plan.inputSources` using
  `plan.inputMode.pullMode` and passes the resulting events to `f`. This lets a `jq` evaluator
  implement `input`/`inputs` purely without adding cross-input mutable state.

---

## 2. Providing a pure `Backend`

To instantiate the `jq` CLI specification for a JSON representation and evaluator, supply a
`Silmaril.Cli.Jq.Backend` value:

| Field | Role |
| --- | --- |
| `Val`, `Compiled` | Carriers for JSON values and compiled filters |
| `nullVal`, `isFalsy` | JSON `null` (for `-n`) and falsiness (`null`/`false`, governing `-e` exit code `1`) |
| `ofString`, `loadRawFile` | String construction for `--arg`/`--args` and `--rawfile` |
| `parseJson`, `loadSlurpFile` | JSON parsing for `--argjson`/`--jsonargs` and `--slurpfile` |
| `readInputs : InputMode → List (String × Bytes) → Except String (List (InputEvent Val))` | Decode all input sources into `.value v` / `.parseError msg` events under `InputMode` |
| `compile : String → EnvBindings Val → List String → Except String Compiled` | Compile filter source with resolved named/positional `$ARGS` and `-L` library paths |
| `runFilter : Compiled → Val → FilterOutcome Val` | Evaluate compiled filter on one input value (pure per-value seam; excludes `input`/`inputs`) |
| `runFilterStream : Option (Compiled → Val → List (InputEvent Val) → FilterOutcome Val × List (InputEvent Val))` | Optional stream-aware seam (`none` by default) threading remaining `InputEvent`s for `input`/`inputs`, including under `-n` via `InputMode.pullMode` |
| `usesStreamPull : Compiled → Bool` | Conservative predicate (`fun _ => true` by default); when `false` under `-n`, `execRunPlanWith` skips loading input files / decoding stdin (preserving lazy `-n` behavior for plain filters) |
| `formatValue : OutputMode → Val → Except String Bytes` | Serialize one output value under `OutputMode` (indentation, raw/ASCII strings, `--raw-output0` NUL check, separator) |
| `buildConfig`, `validateJqColors`, `decodeFilter` | Optional defaults for `--build-configuration`, `$JQ_COLORS` warning, and `-f` UTF-8 decoding |

### Minimal worked `Backend` and `exec` examples

The following minimal pure backend (from `Silmaril.Cli.Jq.DocExamples`) demonstrates the exact
contract without depending on any external JSON parser or `jq` evaluator:

```lean
import Silmaril.Cli.Jq.Thms

open Silmaril.Cli Silmaril.Cli.Jq

inductive MiniVal where
  | null
  | bool (b : Bool)
  | str (bs : Bytes)
deriving DecidableEq, Repr

inductive MiniProg where
  | id
  | emitEmpty
  | pullOne
  | halt (code : Int)
deriving DecidableEq, Repr

def miniBackend : Backend where
  Val := MiniVal
  Compiled := MiniProg
  nullVal := .null
  isFalsy
    | .null | .bool false => true
    | .bool true | .str _ => false
  ofString s := .str (utf8 s)
  loadRawFile bs := .str bs
  parseJson
    | "null" => .ok .null
    | "true" => .ok (.bool true)
    | "false" => .ok (.bool false)
    | s => .error ("unsupported literal: " ++ s)
  loadSlurpFile bs := .ok (.str bs)
  readInputs mode sources :=
    match sources with
    | [(_, bs)] =>
      match mode with
      | .rawLines | .rawSlurp => .ok [.value (.str bs)]
      | _ =>
        match bs with
        | [] => .ok []
        | [116] => .ok [.value (.bool true)]
        | [102] => .ok [.value (.bool false)]
        | [98, 116] => .ok [.parseError "bad token", .value (.bool true)]
        | other => .ok [.value (.str other)]
    | _ => .ok []
  compile src _ _ :=
    match src with
    | "." => .ok .id
    | "empty" => .ok .emitEmpty
    | "input" => .ok .pullOne
    | "halt7" => .ok (.halt 7)
    | _ => .error "unknown filter"
  runFilter prog v :=
    match prog with
    | .id => { outputs := [v] }
    | .emitEmpty | .pullOne => { outputs := [] }
    | .halt c => { term := .halt (some c) none }
  formatValue outMode v :=
    let sep : Bytes :=
      match outMode.separator with
      | .newline => [10]
      | .none => []
      | .nul => [0]
    match v with
    | .null => .ok ([110, 117, 108, 108] ++ sep)       -- "null"
    | .bool true => .ok ([116, 114, 117, 101] ++ sep)  -- "true"
    | .bool false => .ok ([102, 97, 108, 115, 101] ++ sep) -- "false"
    | .str bs =>
      if outMode.separator == .nul && bs.contains (0 : UInt8) then
        .error "NUL byte in --raw-output0 string"
      else
        .ok (bs ++ sep)

def rootConv : PathConv := fun p => some ⟨".", [p]⟩

-- Opt into `runFilterStream` to pull subsequent `InputEvent`s (e.g. `-n input`):
def streamMiniBackend : Backend :=
  { miniBackend with
    runFilterStream := some fun prog v rest =>
      match prog with
      | .pullOne =>
        match rest with
        | .value next :: tail => ({ outputs := [next] }, tail)
        | _ => ({ term := .runtimeError "break" }, [])
      | other => (miniBackend.runFilter other v, rest) }
```

With `miniBackend` in place, option normalization, exit codes (`0`, `1`, `2`, `3`, `4`, `5`,
`halt`), and `--seq` recovery are kernel-checkable:

```lean
-- `-M` overrides `-C` and `NO_COLOR`; `-c` selects compact indentation.
example :
    (match normalize TtyCtx.interactive (some "1") (parseArgs ["-C", "-M", "-c", "."]) with
    | .run p => (p.outputMode.colorOutput, p.outputMode.indent)
    | _ => (true, .tab)) = (false, .compact) := by decide

-- `-e` exit codes: truthy → 0, falsy → 1, no output → 4, compile error → 3, halt → 7.
example :
    (exec miniBackend TtyCtx.pipes rootConv { args := ["-e", "."], stdin := [116] }).exit = 0 := by
  decide
example :
    (exec miniBackend TtyCtx.pipes rootConv { args := ["-e", "."], stdin := [102] }).exit = 1 := by
  decide
example :
    (exec miniBackend TtyCtx.pipes rootConv { args := ["-e", "empty"], stdin := [116] }).exit = 4 := by
  decide
example :
    (exec miniBackend TtyCtx.pipes rootConv { args := ["???"], stdin := [116] }).exit = 3 := by
  decide
example :
    (exec miniBackend TtyCtx.pipes rootConv { args := ["halt7"], stdin := [116] }).exit = 7 := by
  decide

-- Parse error is fatal (exit 5) normally, but non-fatal under `--seq`.
example :
    (exec miniBackend TtyCtx.pipes rootConv { args := ["."], stdin := [98, 116] }).exit = 5 := by
  decide
example :
    let r := exec miniBackend TtyCtx.pipes rootConv { args := ["--seq", "."], stdin := [98, 116] }
    (r.stdout, r.exit) = ([116, 114, 117, 101, 10], 0) := by decide -- "true\n"

-- With `runFilterStream` supplied, `-n input` pulls from stdin using `InputMode.pullMode`.
example :
    let r := exec streamMiniBackend TtyCtx.pipes rootConv { args := ["-n", "input"], stdin := [116] }
    (r.stdout, r.exit) = ([116, 114, 117, 101, 10], 0) := by decide -- "true\n"
```

---

## 3. CLI institution levels (`L1`, `L2`, `L3`)

`Silmaril.Cli.Jq` exposes the same `Backend`-parameterized specification at all three observation
levels of `Silmaril.Cli.Institution`:

| Level | Declaration | Signature | Inputs observed | Outputs observed |
| --- | --- | --- | --- | --- |
| **`L3`** (full) | `spec B tty conv D` | `Spec` (`Level.full.sig`) | `args`, `env` (`NO_COLOR`, `JQ_COLORS`), `stdin`, `fs` (via `conv : PathConv`), restricted to domain `D : Dom` (`Dom.all`, `Dom.stdin`, `Dom.noFiles`, `Dom.infoOnly`) | `stdout`, `stderr`, `exit`, and `o.fs = i.fs` (read-only) |
| **`L2`** (command) | `cmd B tty` / `cmdOn B tty D2` | `Sen Level.command.sig` | `args` and `stdin` (empty environment, empty filesystem) | `stdout`, `stderr`, `exit` |
| **`L1`** (stream) | `stdin B tty` | `Sen Level.stream.sig` | `stdin` only (no arguments — default `.` under `TtyCtx.pipes`) | `stdout`, `exit` |

### Proved level-transfer laws (`Silmaril.Cli.Jq.Thms`)

- `spec_anti`: weakening the domain `D' ⊆ D` refines the `L3` specification.
- `spec_le_lift_cmd` / `spec_le_lift_cmdOn`: `L3` (`spec B tty conv Dom.all`) refines `Level.lift (cmd B tty)` at `L2`.
- `spec_le_lift_stdin`: `L3` on `Dom.stdin` refines `Level.lift (stdin B tty)` at `L1`.

Through `Level.sat_lift_iff`, any `L3` model `M` satisfying `spec` automatically satisfies `cmd`
at `L2` and `stdin` at `L1` via its institution reducts:

```lean
open Silmaril.Cli.Institution (Level Model)

example (M : Model Level.full.sig)
    (h : M.Sat (spec miniBackend TtyCtx.pipes rootConv Dom.all)) :
    (Level.reduct .command M).Sat (cmd miniBackend TtyCtx.pipes) ∧
    (Level.reduct .stream M).Sat (stdin miniBackend TtyCtx.pipes) := by
  refine ⟨?_, ?_⟩
  · exact (Level.sat_lift_iff _ _).mp (h.mono (spec_le_lift_cmd miniBackend TtyCtx.pipes rootConv))
  · exact (Level.sat_lift_iff _ _).mp
      (h.mono ((spec_anti miniBackend TtyCtx.pipes rootConv fun _ _ => trivial).trans
        (spec_le_lift_stdin miniBackend TtyCtx.pipes rootConv)))
```

---

## 4. Reference `Lean.Json` codec (`Silmaril.Cli.Jq.JsonCodec`)

Rather than implementing every codec field of `Backend` by hand, callers targeting `Lean.Json`
can supply only a `JsonCodec.QueryEngine` (`Compiled`, `compile`, `runFilter`, and optional
`runFilterStream`) and call `JsonCodec.mkBackend`:

- **`JsonCodec.identityEngine` / `identityBackend`**: ready-made `Backend` supporting `"."` over
  `Lean.Json`.
- **`JsonCodec.identityStreamEngine` / `identityStreamBackend`**: ready-made stream-aware
  `Backend` supporting `"."` and `"inputs"` (including `-n inputs` and `-n -R inputs`).

### Worked examples

```lean
import Silmaril.Cli.Jq.JsonCodec.Thms

open Silmaril.Cli Silmaril.Cli.Jq Silmaril.Cli.Jq.JsonCodec
open Silmaril.Cli.Institution (Level)

private def outStr (r : Outcome) : Option String :=
  String.fromUTF8? ⟨r.stdout.toArray⟩

-- Multi-value JSON stdin through `identityBackend` (`mkBackend identityEngine`):
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["-c", "."], stdin := utf8 "{\"b\":1,\"a\":2} [3]" }
  (outStr r, r.exit) == (some "{\"a\":2,\"b\":1}\n[3]\n", 0)

-- Stream-aware `-n inputs` through `identityStreamBackend` (`mkBackend identityStreamEngine`):
#guard
  let r := exec identityStreamBackend TtyCtx.pipes rootConv
    { args := ["-n", "-c", "inputs"], stdin := utf8 "1 2 3" }
  (outStr r, r.exit) == (some "1\n2\n3\n", 0)

-- RFC 7464 `--seq` resynchronizes on RS (0x1e), logs bad records as warnings, and emits RS-prefixed output:
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["--seq", "-c", "."], stdin := [0x1e] ++ utf8 "bad\n" ++ [0x1e] ++ utf8 "1\n" }
  (r.stdout, r.exit) == ([0x1e] ++ utf8 "1\n", 0)

-- `--stream` emits `[path, leaf]` and closing `[path]` events; `--stream-errors` emits `[msg, path]`:
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["--stream", "-c", "."], stdin := utf8 "[1,2]" }
  (outStr r, r.exit) == (some "[[0],1]\n[[1],2]\n[[1]]\n", 0)
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["--stream-errors", "-c", "."], stdin := utf8 "[1," }
  r.exit == 0 && (outStr r).any (fun s => s.startsWith "[[0],1]\n[")

-- Non-streaming duplicate keys fail with exit 5:
#guard (exec identityBackend TtyCtx.pipes rootConv
  { args := ["-c", "."], stdin := utf8 "{\"a\":1,\"a\":2}" }).exit == 5

-- Any `QueryEngine` plugged into `mkBackend` inherits the `L3 → L2 / L1` transfer laws:
example (E : QueryEngine) :
    spec (mkBackend E) TtyCtx.pipes rootConv Dom.all ≤
      Level.lift (cmd (mkBackend E) TtyCtx.pipes) :=
  mkBackend_spec_le_lift_cmd E TtyCtx.pipes rootConv
```

### Codec scope and differences from upstream `jq` 1.8.1 (`codecPolicy`)

| Area | Status in `JsonCodec` | Details / difference from upstream `jq` 1.8.1 |
| --- | --- | --- |
| **Input**: `-n`, `-R`, `-Rs`, multi-value JSON, `-s`, `--seq`, `--seq -s`, `--argjson`, `--jsonargs`, `--rawfile`, `--slurpfile` | Supported | Matches `jq` 1.8.1 line splitting (`'\n'` only, preserving `'\r'`), empty `-R` (0 values), empty `-Rs` (`""`), empty `-s` (`[]`), stop-at-first-parse-error ordering, and RFC 7464 `--seq` RS (`0x1e`) resynchronization / top-level primitive truncation detection / non-fatal parse warnings under `--seq -s` |
| **Output**: `-c`, `--indent 0..7`, `--tab` / `--indent -1`, `-r`, `-a`, `-ra`, `-j`, `--raw-output0`, `--seq` | Supported | Matches `jq` 1.8.1 empty `[]`/`{}` formatting, `--indent 0` newlines, lowercase `\uXXXX` + UTF-16 surrogates under `-a`, `--raw-output0` NUL rejection, and RS (`0x1e`) output prefix under `--seq` |
| **Input**: `--stream`, `--stream-errors`, `--stream -s`, `--stream --seq` | Supported | Direct incremental streaming parser over `List Char` (containers are not routed through `Lean.Json.parse`): preserves source key order, duplicate members, empty containers, closing `[path]` end-markers, partial events before parse errors, and `--stream-errors` `[msg, path]` arrays |
| **Output**: `-C` / `colorOutput` ANSI escapes | **Unsupported** | ANSI color sequences are not emitted; plain JSON is rendered |
| **Numbers** | Diverges | Uses `Lean.JsonNumber` (exact arbitrary-precision decimal) rather than IEEE-754 binary64 truncation |
| **Object key order (non-streaming)** | Diverges | In non-streaming modes, `Lean.Json.obj` stores keys in sorted `Ord String` tree order regardless of `-S`. In `--stream`/`--stream-errors`, source key order is preserved. |
| **Duplicate object keys (non-streaming)** | Diverges | In non-streaming modes, `Lean.Json.parse` rejects duplicate keys (exit `5`) instead of `jq` 1.8.1's last-wins collapsing. In `--stream`/`--stream-errors`, duplicate keys are preserved. |
| **UTF-8 bytes** | Diverges | Strict UTF-8 via `String.fromUTF8?`; invalid UTF-8 fails with a read error instead of U+FFFD replacement in `-R` |

---

## 5. End-to-end concrete bridge (`Silmaril.Apps.Jq`)

To run real `Silmaril.Formats.Jq` filters through the `jq` 1.8.1 CLI institution and
`Silmaril.Cli.Jq.JsonCodec` without adding a dependency between the `Cli` and `Formats` regions,
import the neutral bridge module [`Silmaril.Apps.Jq.Thms`](../../../Silmaril/Apps/Jq/Thms.lean)
(backed by [`Silmaril.Apps.Jq.Examples`](../../../Silmaril/Apps/Jq/Examples.lean)):

- **`Silmaril.Apps.Jq.queryEngine` / `backend`**: plugs `Silmaril.Formats.Jq.compile`,
  `runCompiled`, and `Silmaril.Formats.Jq.Stream.runCompiledStream` into `JsonCodec.mkBackend`,
  maps CLI bindings (`--arg`, `--argjson`, `--rawfile`, `--slurpfile`, `--args`, `--jsonargs`) into
  `$ARGS` and `$JQ_BUILD_CONFIGURATION` (`envOfBindings`), and translates `Formats.Jq.Outcome` to
  `FilterOutcome` while preserving outputs emitted before runtime errors (`toFilterOutcome`).
- **`Silmaril.Apps.Jq.runFilterStream` (`input` / `inputs` wired, gated by `mayPullStream`)**:
  `queryEngine` preserves the pure per-value `runFilter` seam while wiring
  `runFilterStream := some runFilterStream` (proved by `queryEngine_runFilterStream_some` and
  `backend_runFilterStream_some`, with 1-to-1 event adapters `toStreamItem` / `ofStreamItem`
  proved by `toStreamItem_ofStreamItem` / `ofStreamItem_toStreamItem`) and
  `usesStreamPull cf := Silmaril.Formats.Jq.Stream.mayPullStream cf.compiled.expr`.
  This enables `input` and `inputs` end-to-end across `-n`, `-n -R`, `-n -Rs`, `-n -s`, multi-file
  shared cursors, `-e` exit status, and non-`-n` `[., input]` consumption loops.
- **Current `-n` input-loading caveat (`mayPullStream`)**:
  - **Plain non-pulling filters** (`mayPullStream = false`, e.g., `1 + 2`, `def f: . + 1; f`):
    under `-n`, input files are never opened and stdin is never decoded, matching `jq` 1.8.1 even
    with a missing file path (`-n -c '1 + 2' missing.json` → exit `0`) or invalid UTF-8 under
    `-n -R`.
  - **Filters with possible pulls** (`mayPullStream = true`, including an untaken branch such as
    `if false then input else 1 end`, a `def` body containing `input`/`inputs` such as
    `def f: input; f`, or a filter argument such as `def g(h): h; g(inputs)`): still load input
    sources conservatively upfront under `-n`, so a missing/unreadable file or invalid UTF-8 under
    `-n -R` exits `2` even if the pull is never reached at runtime. Invalid JSON stdin under `-n`
    without `-R` remains deferred as `.parseError` and ignored if unpulled.
  - Regression examples: [`Silmaril/Apps/Jq/Examples.lean`](../../../Silmaril/Apps/Jq/Examples.lean)
    and [`Silmaril/Formats/Jq/StreamExamples.lean`](../../../Silmaril/Formats/Jq/StreamExamples.lean).
- **`Silmaril.Apps.Jq.exec` / `execCmd` / `spec` / `cmd` / `cmdOn` / `stdin`**: ready-to-run
  operational entry points and `L3`/`L2`/`L1` CLI institution sentences with proved level
  transfers (`spec_le_lift_cmd`, `spec_le_lift_stdin`).

### Worked examples (from `Silmaril.Apps.Jq.Examples`)

```lean
import Silmaril.Apps.Jq.Thms

open Silmaril.Cli Silmaril.Cli.Jq

private def dotConv : PathConv := fun p => some ⟨".", [p]⟩

private def runJq (args : List String) (stdinStr : String := "") : Silmaril.Cli.Jq.Outcome :=
  Silmaril.Apps.Jq.exec TtyCtx.pipes dotConv { args := args, stdin := utf8 stdinStr } "silmaril-test"

private def outText (r : Silmaril.Cli.Jq.Outcome) : Option String :=
  String.fromUTF8? ⟨r.stdout.toArray⟩

-- Real `Formats.Jq` filter + `--arg` / `--argjson` + `--stream` / `--seq`:
#guard
  let r := runJq ["-c", ".xs[] | select(. > 2)"] "{\"xs\":[1,2,3,4]}"
  (outText r, r.exit) == (some "3\n4\n", 0)

#guard
  let r := runJq ["-c", "--arg", "k", "hi", "--argjson", "n", "7", "{k: $k, n: ($n + 1)}"] "{}"
  (outText r, r.exit) == (some "{\"k\":\"hi\",\"n\":8}\n", 0)

#guard
  let r := runJq ["--stream", "-c", "select(length == 2)"] "{\"a\":1,\"b\":[]}"
  (outText r, r.exit) == (some "[[\"a\"],1]\n[[\"b\"],[]]\n", 0)

-- Outputs before a runtime error stay on stdout (exit 5); unsupported syntax exits 3:
#guard
  let r := runJq ["-c", "1, 2, error(\"boom\"), 3"] "null"
  (outText r, r.exit) == (some "1\n2\n", 5)

#guard (runJq ["-c", "module {}; ."] "null").exit == 3

-- `input` / `inputs` via wired `runFilterStream` (`-n`, `-n -R`, non-`-n` shared cursor, EOF exit 5, deferred JSON parse error):
#guard
  let r := runJq ["-n", "-c", "[inputs]"] "1\n2\n3\n"
  (outText r, r.exit) == (some "[1,2,3]\n", 0)

#guard
  let r := runJq ["-n", "-R", "-c", "inputs"] "x\ny\n"
  (outText r, r.exit) == (some "\"x\"\n\"y\"\n", 0)

#guard
  let r := runJq ["-c", "[., input]"] "1\n2\n3\n4\n"
  (outText r, r.exit) == (some "[1,2]\n[3,4]\n", 0)

#guard
  let r := runJq ["-n", "-c", "input"] ""
  (outText r, r.stderr.isEmpty, r.exit) == (some "", false, 5)

#guard
  let r := runJq ["-n", "-c", "1 + 2"] "INVALID"
  (outText r, r.exit) == (some "3\n", 0)

-- Lazy `-n` for plain filters (skips missing files / invalid `-n -R` UTF-8) vs. conservative `def` pull:
#guard
  let r := runJq ["-n", "-c", "1 + 2", "missing.json"] ""
  (outText r, r.exit) == (some "3\n", 0)

#guard
  let r := runJq ["-n", "-c", "def f: . + 1; f", "missing.json"] ""
  (outText r, r.exit) == (some "1\n", 0)

#guard
  let r := runJq ["-n", "-c", "def f: input; f", "missing.json"] ""
  r.exit == 2
```

---

## 6. Public API summary

| Module | Key declarations |
| --- | --- |
| [`Silmaril.Cli.Jq.Defs`](../../../Silmaril/Cli/Jq/Defs.lean) | `jqVersion`, `defaultLibraryPaths`, `TtyCtx`, `PathConv`, `modelingMatrix`, `IndentMode`, `StringMode`, `Separator`, `InputMode`, `InputMode.pullMode`, `OutputMode`, `FilterSource`, `VarBinding`, `PositionalArg`, `InputSources`, `ExitStatusMode`, `parseArgs`, `normalize`, `RunPlan`, `Action`, `RetCode`, `LastResult`, `computeExitCode`, `Backend`, `Outcome`, `exec`, `execCmd`, `Dom`, `spec`, `cmd`, `cmdOn`, `stdin` |
| [`Silmaril.Cli.Jq.Thms`](../../../Silmaril/Cli/Jq/Thms.lean) | Lexical/parsing laws (`isOptish_*`, `parseIndent_*`, `addBinding_first_wins`, `parseArgs_*`), color/output/input/filter precedence laws (`resolveColor_*`, `resolveStringMode_*`, `resolveSeparator_*`, `resolveInputMode_*`, `pullMode_*`, `resolveFilterSource_*`), exit-status laws (`computeExitCode_*`, `updateLastResult_*`), and institution transfers (`spec_anti`, `spec_le_lift_cmdOn`, `spec_le_lift_cmd`, `spec_le_lift_stdin`) |
| [`Silmaril.Cli.Jq.JsonCodec.Defs`](../../../Silmaril/Cli/Jq/JsonCodec/Defs.lean) | `codecPolicy`, `QueryEngine`, `identityEngine`, `identityStreamEngine`, `splitRawLines`, `parseJsonValues`, `splitSeqRecords`, `parseSeqRecord`, `parseSeqValues`, `slurpSeqEvents`, `StreamFrame`, `pathOfStack`, `streamErrEvent`, `parseStreamChars`, `parseStreamSeqValues`, `readJsonInputs`, `loadJsonSlurpFile`, `renderJson`, `formatJsonValue`, `mkBackend`, `identityBackend`, `identityStreamBackend` |
| [`Silmaril.Cli.Jq.JsonCodec.Thms`](../../../Silmaril/Cli/Jq/JsonCodec/Thms.lean) | `mkBackend_val`, `mkBackend_isFalsy_*`, `parseSeqValues_empty`, `parseSeqRecord_empty`, `slurpSeqEvents_*`, `pathOfStack_nil`, `streamErrEvent_*`, `parseStreamChars_empty`, `parseStreamSeqValues_empty`, `splitRawLines_empty`, `slurpEvents_*`, `renderJson_*`, `mkBackend_spec_le_lift_cmd`, `mkBackend_spec_le_lift_stdin` |
| [`Silmaril.Apps.Jq.Defs`](../../../Silmaril/Apps/Jq/Defs.lean) & [`Thms`](../../../Silmaril/Apps/Jq/Thms.lean) | Concrete `Formats.Jq` ↔ `Cli.Jq.JsonCodec` bridge: `CompiledFilter`, `argsObject`, `envOfBindings`, `toFilterOutcome`, `toStreamItem`, `ofStreamItem`, `runFilterStream`, `compileFilter`, `queryEngine`, `backend`, `exec`, `execCmd`, `spec`, `cmd`, `cmdOn`, `stdin`; theorems `queryEngine_runFilterStream_some`, `backend_runFilterStream_some`, `toStreamItem_ofStreamItem`, `ofStreamItem_toStreamItem`, `toFilterOutcome_*`, `envOfBindings_args`, `compileFilter_error`, `spec_le_lift_cmd`, `spec_le_lift_stdin` |
| [`Silmaril.Cli.Jq.Examples`](../../../Silmaril/Cli/Jq/Examples.lean), [`JsonCodec.Examples`](../../../Silmaril/Cli/Jq/JsonCodec/Examples.lean) & [`Apps.Jq.Examples`](../../../Silmaril/Apps/Jq/Examples.lean) | `toyBackend` CLI tests, `JsonCodec` round-trip tests, and end-to-end `jq-1.8.1`-cross-checked `Apps.Jq` CLI tests |
| [`Silmaril.Cli.Jq.DocExamples`](../../../Silmaril/Cli/Jq/DocExamples.lean) | `miniBackend`, `streamMiniBackend`, `JsonCodec` checks, and runnable examples backing this page |
