module

public import Silmaril.Cli.Jq.Thms

/-!
# `jq` 1.8.1 CLI specification: integration example and kernel-checked tests

Demonstrates the `Backend` integration API with a minimal toy value/filter backend (`toyBackend`)
and exercises option parsing, normalization, option interactions, exit statuses, multi-input `-e`
tracking, error paths, and `L3 → L2 / L1` institution transfers via kernel-checked `rfl` tests.
-/

@[expose] public section

namespace Silmaril.Cli.Jq.Examples

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Institution (Level Model)

/-! ## Option parsing and normalization tests -/

/-- Short-option clustering and attached `-L` directory. -/
example :
    normalize TtyCtx.pipes none (parseArgs ["-nrcSL/opt/jq", "."]) =
      .run {
        filter := .inline "."
        inputMode := .nullInput false false false
        outputMode := {
          indent := .compact
          stringMode := .raw
          separator := .newline
          sortKeys := true
          asciiOutput := false
          colorOutput := false
          seqOutput := false
          unbuffered := false
        }
        exitStatus := .normal
        bindings := []
        positionals := []
        inputSources := .stdin
        libPaths := ["/opt/jq"]
        debug := {}
      } := by decide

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

/-- Named bindings are first-wins; `--args` and `--jsonargs` can be switched mid-command. -/
example :
    (match normalize TtyCtx.pipes none
      (parseArgs ["--arg", "x", "first", "--argjson", "x", "{bad", "--args", ".", "a", "--jsonargs", "1"]) with
    | .run p => (p.bindings, p.positionals)
    | _ => ([], [])) = ([.arg "x" "first"], [.string "a", .json "1"]) := by decide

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
  | str (s : String)
deriving DecidableEq, Repr

/-- Minimal compiled filter set for end-to-end CLI tests. -/
inductive ToyProg where
  | id
  | emitFalse
  | emitEmpty
  | emitIfTruthy
  | failRuntime
  | haltWith (code : Int)
deriving DecidableEq, Repr

/-- Toy `Backend` instantiation for kernel-checked CLI tests. -/
def toyBackend : Backend where
  Val := ToyVal
  Compiled := ToyProg
  nullVal := .null
  isFalsy
    | .null | .bool false => true
    | .bool true | .str _ => false
  ofString s := .str s
  loadRawFile bs := .str (String.fromUTF8? ⟨bs.toArray⟩ |>.getD "")
  parseJson
    | "null" => .ok .null
    | "true" => .ok (.bool true)
    | "false" => .ok (.bool false)
    | other => .error ("invalid toy JSON: " ++ other)
  loadSlurpFile bs :=
    match String.fromUTF8? ⟨bs.toArray⟩ with
    | some s => .ok (.str s)
    | none => .error "bad utf8"
  readInputs mode sources :=
    match sources with
    | [(_, bs)] =>
      match String.fromUTF8? ⟨bs.toArray⟩ with
      | none => .error "bad utf8"
      | some s =>
        match mode with
        | .rawLines | .rawSlurp => .ok [.value (.str s)]
        | _ =>
          match s with
          | "" => .ok []
          | "true" => .ok [.value (.bool true)]
          | "false" => .ok [.value (.bool false)]
          | "null" => .ok [.value .null]
          | "true false" => .ok [.value (.bool true), .value (.bool false)]
          | "bad" => .ok [.parseError "unexpected token"]
          | "bad true" => .ok [.parseError "unexpected token", .value (.bool true)]
          | other => .ok [.value (.str other)]
    | _ => .ok []
  compile src _ _ :=
    match src with
    | "." => .ok .id
    | "false" => .ok .emitFalse
    | "empty" => .ok .emitEmpty
    | "select(.)" => .ok .emitIfTruthy
    | "error" => .ok .failRuntime
    | "halt7" => .ok (.haltWith 7)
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
    | .failRuntime => { term := .runtimeError "boom" }
    | .haltWith c => { term := .halt (some c) (some (utf8 "halted\n")) }
  formatValue outMode v :=
    let sep : Bytes :=
      match outMode.separator with
      | .newline => utf8 "\n"
      | .none => []
      | .nul => [0]
    match v with
    | .null => .ok (utf8 "null" ++ sep)
    | .bool true => .ok (utf8 "true" ++ sep)
    | .bool false => .ok (utf8 "false" ++ sep)
    | .str s =>
      if outMode.separator == .nul && s.toList.contains (Char.ofNat 0) then
        .error "Cannot dump a string containing NUL with --raw-output0 option"
      else
        match outMode.stringMode with
        | .raw => .ok (utf8 s ++ sep)
        | .json | .rawAscii => .ok (utf8 ("\"" ++ s ++ "\"") ++ sep)
  buildConfig := "toy-config"

/-- Path convention mapping any filename to root `"."`. -/
def dotConv : PathConv := fun p => some ⟨".", [p]⟩

/-! ## End-to-end execution tests -/

/-- `-V` prints `jq-1.8.1\n` and exits `0`. -/
example :
    exec toyBackend TtyCtx.pipes dotConv { args := ["-V"] } =
      { stdout := utf8 "jq-1.8.1\n", stderr := [], exit := 0 } := by decide

/-- `-e` with truthy output exits `0`, falsy exits `1`, empty output exits `4`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "."], stdin := utf8 "true" }).exit = 0 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "."], stdin := utf8 "false" }).exit = 1 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-e", "empty"], stdin := utf8 "true" }).exit = 4 := by decide

/-- Multi-input `-e`: second input emits nothing, so `lastResult` from first (`true`) yields exit `0`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["-e", "select(.)"], stdin := utf8 "true false" }).exit = 0 := by decide

/-- Compile error exits `3`, runtime error exits `5`, `halt_error(7)` exits `7`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["???"], stdin := utf8 "true" }).exit = 3 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["error"], stdin := utf8 "true" }).exit = 5 := by decide

example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["halt7"], stdin := utf8 "true" }).exit = 7 := by decide

/-- Missing `-f` filter file exits `2`; present `-f` file runs the filter. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-f", "missing.jq"] }).exit = 2 := by decide

example :
    let fs := Fs.ofList [(⟨".", ["f.jq"]⟩, utf8 "false")]
    (exec toyBackend TtyCtx.pipes dotConv { args := ["-ef", "f.jq"], stdin := utf8 "true", fs := fs }).exit = 1 := by decide

/-- Parse error is fatal (exit `5`) normally, but non-fatal under `--seq` (continues to `true`, exit `0`). -/
example :
    (exec toyBackend TtyCtx.pipes dotConv { args := ["."], stdin := utf8 "bad true" }).exit = 5 := by decide

example :
    let r := exec toyBackend TtyCtx.pipes dotConv { args := ["--seq", "."], stdin := utf8 "bad true" }
    (r.stdout, r.exit) = (utf8 "true\n", 0) := by decide

/-- First-wins `--arg` prevents invalid duplicate `--argjson` from causing a usage error. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["--arg", "x", "ok", "--argjson", "x", "invalid", "-n", "."] }).exit = 0 := by decide

/-- `--raw-output0` rejects strings containing NUL with exit `5`. -/
example :
    (exec toyBackend TtyCtx.pipes dotConv
      { args := ["-R", "--raw-output0", "."], stdin := [97, 0, 98] }).exit = 5 := by decide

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
