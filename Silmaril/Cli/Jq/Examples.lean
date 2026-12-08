module

public import Silmaril.Cli.Jq.Thms

/-!
# `jq` 1.8.1 CLI specification: integration example and kernel-checked tests

Demonstrates the `Backend` integration API with a minimal toy value/filter backend (`toyBackend`)
and exercises option parsing, normalization, option interactions, exit statuses, multi-input `-e`
tracking, error paths, and `L3 → L2 / L1` institution transfers via kernel-checked tests.
-/

@[expose] public section

namespace Silmaril.Cli.Jq.Examples

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Institution (Level Model)

/-! ## Option parsing and normalization tests -/

/-- Short-option clustering (`-nc` and `-rS`). -/
example :
    (match normalize TtyCtx.pipes none (parseArgs ["-nc", "."]) with
    | .run p => (p.filter, p.inputMode, p.outputMode.indent)
    | _ => (.defaultIdentity, .rawLines, .tab)) =
      (.inline ".", .nullInput false false false false false, .compact) := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs ["-rS", "."]) with
    | .run p => (p.outputMode.stringMode, p.outputMode.sortKeys)
    | _ => (.json, false)) = (.raw, true) := by decide

/-- Separate `-L dir` and multiple `-L` paths preserve order. -/
example :
    (match normalize TtyCtx.pipes none (parseArgs ["-L", "/a", "-L/b", "."]) with
    | .run p => p.libPaths
    | _ => []) = ["/a", "/b"] := by decide

/-- `--` stops option parsing; `"-"` is a non-option filename. -/
example :
    (match normalize TtyCtx.pipes none (parseArgs ["--", ".", "-"]) with
    | .run p => (p.filter, p.inputSources)
    | _ => (.defaultIdentity, .stdin)) = (.inline ".", .files ["-"]) := by decide

/-- Indentation last-wins across `-c`, `--indent`, and `--tab`. -/
example :
    (match normalize TtyCtx.pipes none (parseArgs ["-c", "--indent", "4", "."]) with
    | .run p => p.outputMode.indent
    | _ => .compact) = .spaces ⟨4, by decide⟩ := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs ["--indent", "4", "-c", "."]) with
    | .run p => p.outputMode.indent
    | _ => .tab) = .compact := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs ["--indent", "-1", "."]) with
    | .run p => p.outputMode.indent
    | _ => .compact) = .tab := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs ["--indent", "0", "."]) with
    | .run p => p.outputMode.indent
    | _ => .compact) = .spaces ⟨0, by decide⟩ := by decide

example :
    parseArgs ["--indent", "8", "."] = .error (.invalidIndent "8") := by decide

/-- Color precedence: `-M` beats `-C` in both orders; `NO_COLOR` non-empty disables TTY color. -/
example :
    (match normalize TtyCtx.interactive none (parseArgs ["-C", "-M", "."]) with
    | .run p => p.outputMode.colorOutput
    | _ => true) = false := by decide

example :
    (match normalize TtyCtx.interactive none (parseArgs ["-M", "-C", "."]) with
    | .run p => p.outputMode.colorOutput
    | _ => true) = false := by decide

example :
    (match normalize TtyCtx.interactive (some "1") (parseArgs ["."]) with
    | .run p => p.outputMode.colorOutput
    | _ => true) = false := by decide

example :
    (match normalize TtyCtx.interactive (some "") (parseArgs ["."]) with
    | .run p => p.outputMode.colorOutput
    | _ => false) = true := by decide

example :
    (match normalize TtyCtx.interactive (some "1") (parseArgs ["-C", "."]) with
    | .run p => p.outputMode.colorOutput
    | _ => false) = true := by decide

/-- Output string/separator interactions: `-r -a`, `-j`, `--raw-output0`. -/
example :
    (match normalize TtyCtx.pipes none (parseArgs ["-ra", "."]) with
    | .run p => (p.outputMode.stringMode, p.outputMode.separator)
    | _ => (.json, .nul)) = (.rawAscii, .newline) := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs ["-j", "."]) with
    | .run p => (p.outputMode.stringMode, p.outputMode.separator)
    | _ => (.json, .nul)) = (.raw, .none) := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs ["--raw-output0", "."]) with
    | .run p => (p.outputMode.stringMode, p.outputMode.separator)
    | _ => (.json, .newline)) = (.raw, .nul) := by decide

/-- Input mode interactions: `-R` overrides `--stream`; `--stream-errors` implies `--stream`. -/
example :
    (match normalize TtyCtx.pipes none (parseArgs ["-R", "--stream", "."]) with
    | .run p => p.inputMode
    | _ => .rawSlurp) = .rawLines := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs ["-s", "--stream-errors", "--seq", "."]) with
    | .run p => p.inputMode
    | _ => .rawLines) = .jsonStreamSlurp true true := by decide

/-- Named bindings are first-wins. -/
example :
    (match normalize TtyCtx.pipes none
      (parseArgs ["--arg", "x", "first", "--argjson", "x", "{bad", "."]) with
    | .run p => p.bindings
    | _ => []) = [.arg "x" "first"] := by decide

/-- `--args` and `--jsonargs` can be switched mid-command. -/
example :
    (match normalize TtyCtx.pipes none
      (parseArgs ["--args", ".", "a", "--jsonargs", "1"]) with
    | .run p => p.positionals
    | _ => []) = [.string "a", .json "1"] := by decide

/-- Early-exit info options win even with trailing unknown flags. -/
example :
    parseArgs ["-V", "--does-not-exist"] = .version := by decide

example :
    parseArgs ["-nh", "--does-not-exist"] = .help := by decide

/-- Interactive TTY without a filter is a usage error; non-TTY defaults to `.`. -/
example :
    normalize TtyCtx.interactive none (parseArgs []) = .usageError .missingFilter := by decide

example :
    (match normalize TtyCtx.pipes none (parseArgs []) with
    | .run p => p.filter
    | _ => .inline "") = .defaultIdentity := by decide

/-! ## Minimal toy backend demonstrating the integration API -/

/-- Minimal value domain for testing the CLI control flow without JSON/jq query semantics. -/
inductive ToyVal where
  | null
  | bool (b : Bool)
  | bytes (bs : Bytes)
deriving DecidableEq, Repr

/-- Minimal compiled filter set for end-to-end CLI tests. -/
inductive ToyProg where
  | id
  | emitFalse
  | emitEmpty
  | emitIfTruthy
  | emitIfFalsy
  | failRuntime
  | haltWith (code : Int)
  | haltNeg4IfFalsy
  | pullAllInputs
  | pullOneInput
deriving DecidableEq, Repr

/-- Pure byte-level toy `Backend` instantiation for kernel-checked CLI tests:
`[116]` = `true`, `[102]` = `false`, `[110]` = `null`, `[116, 102]` = `true` then `false`,
`[98, 116]` = parse error then `true`. -/
def toyBackend : Backend where
  Val := ToyVal
  Compiled := ToyProg
  nullVal := .null
  isFalsy
    | .null | .bool false => true
    | .bool true | .bytes _ => false
  ofString s := .bytes (s.toList.map fun c => UInt8.ofNat c.toNat)
  loadRawFile bs := .bytes bs
  parseJson
    | "null" => .ok .null
    | "true" => .ok (.bool true)
    | "false" => .ok (.bool false)
    | other => .error ("invalid toy JSON: " ++ other)
  loadSlurpFile bs := .ok (.bytes bs)
  readInputs mode sources :=
    match sources with
    | [(_, bs)] =>
      match mode with
      | .rawLines | .rawSlurp => .ok [.value (.bytes bs)]
      | _ =>
        match bs with
        | [] => .ok []
        | [116] => .ok [.value (.bool true)]
        | [102] => .ok [.value (.bool false)]
        | [110] => .ok [.value .null]
        | [116, 102] => .ok [.value (.bool true), .value (.bool false)]
        | [102, 116] => .ok [.value (.bool false), .value (.bool true)]
        | [98] => .ok [.parseError "unexpected token"]
        | [98, 116] => .ok [.parseError "unexpected token", .value (.bool true)]
        | other => .ok [.value (.bytes other)]
    | _ => .ok []
  compile src _ _ :=
    match src with
    | "." => .ok .id
    | "false" => .ok .emitFalse
    | "empty" => .ok .emitEmpty
    | "select(.)" => .ok .emitIfTruthy
    | "select(. == false)" => .ok .emitIfFalsy
    | "error" => .ok .failRuntime
    | "halt7" => .ok (.haltWith 7)
    | "halt-1" => .ok (.haltWith (-1))
    | "halt-4-on-false" => .ok .haltNeg4IfFalsy
    | "inputs" => .ok .pullAllInputs
    | "input" => .ok .pullOneInput
    | _ => .error "compile error"
  runFilter prog v :=
    match prog with
    | .id => { outputs := [v] }
    | .emitFalse => { outputs := [.bool false] }
    | .emitEmpty => { outputs := [] }
    | .emitIfTruthy =>
      match v with
      | .bool true => { outputs := [.bool true] }
      | _ => { outputs := [] }
    | .emitIfFalsy =>
      match v with
      | .bool false => { outputs := [.bool false] }
      | _ => { outputs := [] }
    | .failRuntime => { term := .runtimeError "boom" }
    | .haltWith c => { term := .halt (some c) (some [104, 10]) }
    | .haltNeg4IfFalsy =>
      match v with
      | .bool true => { outputs := [.bool true] }
      | _ => { term := .halt (some (-4)) none }
    | .pullAllInputs | .pullOneInput => { outputs := [] }
  formatValue outMode v :=
    let sep : Bytes :=
      match outMode.separator with
      | .newline => [10]
      | .none => []
      | .nul => [0]
    match v with
    | .null => .ok ([110] ++ sep)
    | .bool true => .ok ([116] ++ sep)
    | .bool false => .ok ([102] ++ sep)
    | .bytes bs =>
      if outMode.separator == .nul && bs.contains (0 : UInt8) then
        .error "Cannot dump a string containing NUL with --raw-output0 option"
      else
        match outMode.stringMode with
        | .raw => .ok (bs ++ sep)
        | .json | .rawAscii => .ok ([34] ++ bs ++ [34] ++ sep)
  buildConfig := "toy-config"
  decodeFilter
    | [102] => .ok "false"
    | [46] => .ok "."
    | _ => .error "unsupported toy filter bytes"

/-- Stream-aware variant of `toyBackend` implementing `Backend.runFilterStream` for
`input` and `inputs` pull across the `InputEvent` stream (including under `-n`). -/
def toyStreamBackend : Backend :=
  { toyBackend with
    runFilterStream := some fun prog v rem =>
      match prog with
      | .pullAllInputs =>
        let pulled := rem.filterMap fun
          | .value x => some x
          | .parseError _ => none
        ({ outputs := pulled }, [])
      | .pullOneInput =>
        match rem with
        | .value x :: rest => ({ outputs := [v, x] }, rest)
        | _ => ({ outputs := [v] }, rem)
      | _ => (toyBackend.runFilter prog v, rem) }

/-- Path convention mapping any filename to root `"."`. -/
def dotConv : PathConv := fun p => some ⟨".", [p]⟩

/-! ## End-to-end execution tests -/

/-- `-V` prints `jq-1.8.1\n` and exits `0`. -/
example :
    exec toyBackend TtyCtx.pipes dotConv { args := ["-V"] } =
      { stdout := utf8 "jq-1.8.1\n", stderr := [], exit := 0 } := by
  simp [exec, normalize, parseArgs_version_early, jqVersion]

/-- `-e` with truthy output exits `0`, falsy exits `1`, empty output exits `4`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "."], stdin := [116] }).exit = 0 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "."], stdin := [102] }).exit = 1 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "empty"], stdin := [116] }).exit = 4 := by decide

/-- Multi-input `-e`: second input emits nothing, so `lastResult` from first (`true`) yields exit `0`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["-e", "select(.)"], stdin := [116, 102] }).exit = 0 := by decide

/-- Compile error exits `3`, runtime error exits `5`, `halt_error(7)` exits `7`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["???"], stdin := [116] }).exit = 3 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["error"], stdin := [116] }).exit = 5 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["halt7"], stdin := [116] }).exit = 7 := by decide

/-- Missing `-f` filter file exits `2`; present `-f` file runs the filter. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-f", "missing.jq"] }).exit = 2 := by decide

example :
    let fs := Fs.ofList [(⟨".", ["f.jq"]⟩, [102])]
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-ef", "f.jq"], stdin := [116], fs := fs }).exit = 1 := by decide

/-- Parse error is fatal (exit `5`) normally, but non-fatal under `--seq` (continues to `true`, exit `0`). -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["."], stdin := [98, 116] }).exit = 5 := by decide

example :
    let r := exec toyBackend TtyCtx.pipes dotConv { args := ["--seq", "."], stdin := [98, 116] }
    (r.stdout, r.exit) = ([116, 10], 0) := by decide

/-- First-wins `--arg` prevents invalid duplicate `--argjson` from causing a usage error. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["--arg", "x", "ok", "--argjson", "x", "invalid", "-n", "."] }).exit = 0 := by decide

/-- `--raw-output0` rejects strings containing NUL with exit `5`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["-R", "--raw-output0", "."], stdin := [97, 0, 98] }).exit = 5 := by decide

/-- Oracle-checked exit edge cases: `--seq` with only a parse error (`0` normal, `4` with `-e`),
`-e` multi-input falsy then empty (`1`), `halt_error(-1)` (`0` normal, `1` with `-e`),
and `halt_error(-4)` on 2nd input after `true` (`0` with `-e`). -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["--seq", "."], stdin := [98] }).exit = 0 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "--seq", "."], stdin := [98] }).exit = 4 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["-e", "select(. == false)"], stdin := [102, 116] }).exit = 1 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["halt-1"], stdin := [116] }).exit = 0 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "halt-1"], stdin := [116] }).exit = 1 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["-e", "halt-4-on-false"], stdin := [116, 102] }).exit = 0 := by decide

/-- Stream-aware seam (`Backend.runFilterStream`): `-n inputs` pulls values from stdin,
and `input` consumes the next value from the event stream so it is not re-processed. -/
example :
    let r := exec toyStreamBackend TtyCtx.pipes dotConv
      { args := ["-n", "inputs"], stdin := [116, 102] }
    (r.stdout, r.exit) = ([116, 10, 102, 10], 0) := by decide

example :
    let r := exec toyStreamBackend TtyCtx.pipes dotConv
      { args := ["input"], stdin := [116, 102] }
    (r.stdout, r.exit) = ([116, 10, 102, 10], 0) := by decide

/-! ## Institution satisfaction transfer (`L3 → L2` and `L3 → L1`) -/

/-- Any `L3` model satisfying `spec toyBackend` automatically satisfies `cmd` at `L2`
and `stdin` at `L1` through its institution reducts. -/
example (M : Model Level.full.sig)
    (h : M.Sat (spec toyBackend TtyCtx.pipes dotConv Dom.all)) :
    (Level.reduct .command M).Sat (cmd toyBackend TtyCtx.pipes) ∧
    (Level.reduct .stream M).Sat (stdin toyBackend TtyCtx.pipes) := by
  refine ⟨?_, ?_⟩
  · exact (Level.sat_lift_iff _ _).mp (h.mono (spec_le_lift_cmd toyBackend TtyCtx.pipes dotConv))
  · exact (Level.sat_lift_iff _ _).mp
      (h.mono ((spec_anti toyBackend TtyCtx.pipes dotConv fun _ _ => trivial).trans
        (spec_le_lift_stdin toyBackend TtyCtx.pipes dotConv)))

end Silmaril.Cli.Jq.Examples
