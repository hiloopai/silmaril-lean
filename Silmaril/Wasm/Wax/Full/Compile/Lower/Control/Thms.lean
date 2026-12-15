module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms

import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Control.Step

public section

namespace Silmaril.Wasm.Wax.Full.Lower.Control

open Target (TInstr)

/-- Exact registered lowering of a typed while with a step and no hints on the
while itself. A labelled body closes its block before the step. An unlabelled
body shares the guard scope with the step. Both paths append a branch to the
generated loop. This equality includes the returned state and lowering errors.
It imposes no source typing or termination claim. -/
theorem stepped_while (L : GC.LEnv) (label : Option Label) (c step : TypedInstr)
    (body : Located (List TypedInstr)) info (t : Typing) (s : LState) :
    let lower := lowerWith (lanesWith L)
    let run : LowerM (List TInstr) := do
      let fresh ← freshLoopLabel ((label.map (·.desc)).toList ++ labelsIn ([c, step] ++ body.desc))
      inside (some fresh) do
        let cc ← lower c
        let arm ← inside none do
          let bodyCode := (lowerHooksOf lower).lowerSeq body.desc
          let pre ← match label with
            | none => bodyCode
            | some x => do
              let xs ← inside (some x.desc) bodyCode
              pure [Target.Instr.block (some x.desc) none xs]
          let sc ← lower step
          return pre ++ sc ++ [.br (.id fresh)]
        return [.loop (some fresh) none (cc ++ [.if none none arm []])]
    lower (.mk (.while_ label c (some step) body) info {}) t s = run t s :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Control.stepped_while L label c step body info t s

end Silmaril.Wasm.Wax.Full.Lower.Control
