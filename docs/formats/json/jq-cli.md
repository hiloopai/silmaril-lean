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
lake build --wfail +Silmaril.Cli.Jq.DocExamples +Silmaril.Cli.Jq.Examples +Silmaril.Cli.Jq.Thms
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

## 4. Public API summary

| Module | Key declarations |
| --- | --- |
| [`Silmaril.Cli.Jq.Defs`](../../../Silmaril/Cli/Jq/Defs.lean) | `jqVersion`, `defaultLibraryPaths`, `TtyCtx`, `PathConv`, `modelingMatrix`, `IndentMode`, `StringMode`, `Separator`, `InputMode`, `OutputMode`, `FilterSource`, `VarBinding`, `PositionalArg`, `InputSources`, `ExitStatusMode`, `parseArgs`, `normalize`, `RunPlan`, `Action`, `RetCode`, `LastResult`, `computeExitCode`, `Backend`, `Outcome`, `exec`, `execCmd`, `Dom`, `spec`, `cmd`, `cmdOn`, `stdin` |
| [`Silmaril.Cli.Jq.Thms`](../../../Silmaril/Cli/Jq/Thms.lean) | Lexical/parsing laws (`isOptish_*`, `parseIndent_*`, `addBinding_first_wins`, `parseArgs_*`), color/output/input/filter precedence laws (`resolveColor_*`, `resolveStringMode_*`, `resolveSeparator_*`, `resolveInputMode_*`, `resolveFilterSource_*`), exit-status laws (`computeExitCode_*`, `updateLastResult_noOutput`), and institution transfers (`spec_anti`, `spec_le_lift_cmdOn`, `spec_le_lift_cmd`, `spec_le_lift_stdin`) |
| [`Silmaril.Cli.Jq.Examples`](../../../Silmaril/Cli/Jq/Examples.lean) | `toyBackend` and kernel-checked CLI option, exit-code, `--seq`, `--raw-output0`, `-f`, and `L3 → L2 / L1` tests |
| [`Silmaril.Cli.Jq.DocExamples`](../../../Silmaril/Cli/Jq/DocExamples.lean) | `miniBackend` and runnable examples backing this page |
