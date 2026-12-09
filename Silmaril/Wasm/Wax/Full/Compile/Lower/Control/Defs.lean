module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # The control lane of the lowering

`instruction` of `src/lib-conversion/to_wasm.ml` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for the constructs `Elab.Control` types:
* Blocks keep their Wax labels. A branch to the function body's label is written as a
  depth (`label`/`push`).
* An omitted block type is the typer's inferred results (`blocktype`).
* `while` lowers as `lower_while`, with a fresh `loop`/`loopN` label.
* `?:` is an untyped `select` for numeric and vector results, and a typed one otherwise.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Control

open Target Elab Lower

/-- Whether the control lane owns an instruction. -/
def owns : InstrDesc Annot → Bool
  | .unreachable | .return_ _ | .br .. | .brIf .. | .brTable .. | .select .. | .block .. | .loop ..
  | .if_ .. | .while_ .. => true
  | _ => false

def lowerOwned (h : LowerHooks) (i : TypedInstr) : LowerM (List TInstr) := do
  let t ← read
  match i.desc with
  | .unreachable => return [.unreachable]
  | .return_ v => return (← (v.toList.mapM h.lowerInstr)).flatten ++ [.return]
  | .br l v => return (← (v.toList.mapM h.lowerInstr)).flatten ++ [.br (← labelIdx l)]
  | .brIf l c => return (← h.lowerInstr c) ++ [.brIf (← labelIdx l)]
  | .brTable ls c => do
    let some d := ls.getLast? | throw "br_table needs a default target"
    let idx ← (ls.dropLast).mapM labelIdx
    return (← h.lowerInstr c) ++ [.brTable idx (← labelIdx d)]
  | .select c a b => do
    let code := (← h.lowerInstr a) ++ (← h.lowerInstr b) ++ (← h.lowerInstr c)
    let typ := match t.valType? i with
      | none | some .i32 | some .i64 | some .f32 | some .f64 | some .v128 => none
      | some r => some [valType t.info.remap r]
    return code ++ [.select typ]
  | .block l typ body => do
    let bt ← blockTypeOf typ i
    let code ← inside (l.map (·.desc)) (h.lowerSeq body.desc)
    return [.block (l.map (·.desc)) bt code]
  | .loop l typ body => do
    let bt ← blockTypeOf typ i
    let code ← inside (l.map (·.desc)) (h.lowerSeq body.desc)
    return [.loop (l.map (·.desc)) bt code]
  | .if_ l typ c th el => do
    let bt ← blockTypeOf typ i
    let cc ← h.lowerInstr c
    let tc ← inside (l.map (·.desc)) (h.lowerSeq th.desc)
    let ec ← match el with
      | some e => inside (l.map (·.desc)) (h.lowerSeq e.desc)
      | none => pure []
    return cc ++ [.if (l.map (·.desc)) bt tc ec]
  | .while_ l c step body => do
    -- `lower_while`: `'L: loop { if C { B; S; br 'L } }`, or with both a label and a
    -- continue-expression `'fresh: loop { if C { 'L: do { B } S; br 'fresh } }`.
    let avoid := (l.map (·.desc)).toList ++ labelsIn ([c] ++ step.toList ++ body.desc)
    let fresh ← freshLoopLabel avoid
    match step, l with
    | some st, some bl => do
      inside (some fresh) do
        let cc ← h.lowerInstr c
        let inner ← inside none do
          let b ← inside (some bl.desc) (h.lowerSeq body.desc)
          let sc ← h.lowerInstr st
          return [(Instr.block (some bl.desc) none b : TInstr)] ++ sc ++ [.br (.id fresh)]
        return [.loop (some fresh) none (cc ++ [.if none none inner []])]
    | _, _ => do
      let ll := (l.map (·.desc)).getD fresh
      inside (some ll) do
        let cc ← h.lowerInstr c
        let inner ← inside none do
          let b ← h.lowerSeq body.desc
          let sc ← (step.toList.mapM h.lowerInstr)
          return b ++ sc.flatten ++ [.br (.id ll)]
        return [.loop (some ll) none (cc ++ [.if none none inner []])]
  | _ => throw "not a control instruction"

def lane : LowerLane :=
  ⟨"control", fun h i => if owns i.desc then some <$> lowerOwned h i else pure none⟩

end Silmaril.Wasm.Wax.Full.Lower.Control
