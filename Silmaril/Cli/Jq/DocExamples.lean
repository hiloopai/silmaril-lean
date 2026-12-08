module

public import Silmaril.Cli.Jq.Thms
public import Silmaril.Cli.Jq.JsonCodec.Thms
meta import Silmaril.Cli.Jq.JsonCodec.Defs

/-! # Runnable examples for `docs/formats/json/jq-cli.md`

Checked under `lake build --wfail +Silmaril.Cli.Jq.DocExamples`.
-/

@[expose] public section

namespace Silmaril.Cli.Jq.DocExamples

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Institution (Level Model)

/-! ## 1. Minimal pure `Backend` -/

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
    | .null => .ok ([110, 117, 108, 108] ++ sep)   -- "null"
    | .bool true => .ok ([116, 114, 117, 101] ++ sep) -- "true"
    | .bool false => .ok ([102, 97, 108, 115, 101] ++ sep) -- "false"
    | .str bs =>
      if outMode.separator == .nul && bs.contains (0 : UInt8) then
        .error "NUL byte in --raw-output0 string"
      else
        .ok (bs ++ sep)

def rootConv : PathConv := fun p => some ⟨".", [p]⟩

/-- Opt into the stream-aware pull seam (`runFilterStream`) to support `input`/`inputs`. -/
def streamMiniBackend : Backend :=
  { miniBackend with
    runFilterStream := some fun prog v rest =>
      match prog with
      | .pullOne =>
        match rest with
        | .value next :: tail => ({ outputs := [next] }, tail)
        | _ => ({ term := .runtimeError "break" }, [])
      | other => (miniBackend.runFilter other v, rest) }

/-! ## 2. Option parsing, normalization, and `exec` -/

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

/-! ## 3. Institution levels (`L3` → `L2` and `L1`) -/

example (M : Model Level.full.sig)
    (h : M.Sat (spec miniBackend TtyCtx.pipes rootConv Dom.all)) :
    (Level.reduct .command M).Sat (cmd miniBackend TtyCtx.pipes) ∧
    (Level.reduct .stream M).Sat (stdin miniBackend TtyCtx.pipes) := by
  refine ⟨?_, ?_⟩
  · exact (Level.sat_lift_iff _ _).mp (h.mono (spec_le_lift_cmd miniBackend TtyCtx.pipes rootConv))
  · exact (Level.sat_lift_iff _ _).mp
      (h.mono ((spec_anti miniBackend TtyCtx.pipes rootConv fun _ _ => trivial).trans
        (spec_le_lift_stdin miniBackend TtyCtx.pipes rootConv)))

/-! ## 4. Reference `Lean.Json` codec (`JsonCodec.mkBackend`, `QueryEngine`) -/

section JsonCodecSection

open Silmaril.Cli.Jq.JsonCodec

private def outStr (r : Outcome) : Option String :=
  String.fromUTF8? ⟨r.stdout.toArray⟩

-- Ready-made `identityBackend` (`mkBackend identityEngine`) handles multi-value JSON and `-s`/`-R`/`-c`.
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["-c", "."], stdin := utf8 "{\"b\":1,\"a\":2} [3]" }
  (outStr r, r.exit) == (some "{\"a\":2,\"b\":1}\n[3]\n", 0)

-- Ready-made `identityStreamBackend` (`mkBackend identityStreamEngine`) supports `-n inputs`.
#guard
  let r := exec identityStreamBackend TtyCtx.pipes rootConv
    { args := ["-n", "-c", "inputs"], stdin := utf8 "1 2 3" }
  (outStr r, r.exit) == (some "1\n2\n3\n", 0)

-- RFC 7464 `--seq` resynchronizes on RS (0x1e), skips bad records non-fatally, and emits RS-prefixed output.
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["--seq", "-c", "."], stdin := [0x1e] ++ utf8 "bad\n" ++ [0x1e] ++ utf8 "1\n" }
  (r.stdout, r.exit) == ([0x1e] ++ utf8 "1\n", 0)

-- `--stream` emits `[path, leaf]` and closing `[path]` events; `--stream-errors` emits `[msg, path]`.
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["--stream", "-c", "."], stdin := utf8 "[1,2]" }
  (outStr r, r.exit) == (some "[[0],1]\n[[1],2]\n[[1]]\n", 0)
#guard
  let r := exec identityBackend TtyCtx.pipes rootConv
    { args := ["--stream-errors", "-c", "."], stdin := utf8 "[1," }
  r.exit == 0 && (outStr r).any (fun s => s.startsWith "[[0],1]\n[")
-- Non-streaming duplicate keys fail with exit 5.
#guard (exec identityBackend TtyCtx.pipes rootConv
  { args := ["-c", "."], stdin := utf8 "{\"a\":1,\"a\":2}" }).exit == 5

-- Custom `QueryEngine` plugged into `JsonCodec.mkBackend` inherits `L3 → L2 / L1` transfers.
example (E : QueryEngine) :
    spec (mkBackend E) TtyCtx.pipes rootConv Dom.all ≤
      Level.lift (cmd (mkBackend E) TtyCtx.pipes) :=
  mkBackend_spec_le_lift_cmd E TtyCtx.pipes rootConv

end JsonCodecSection

end Silmaril.Cli.Jq.DocExamples
