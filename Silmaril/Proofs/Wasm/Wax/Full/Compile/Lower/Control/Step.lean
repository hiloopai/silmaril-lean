module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Control

open Silmaril.Wasm.Wax.Full Lower
open Target (TInstr)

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
    lower (.mk (.while_ label c (some step) body) info {}) t s = run t s := by
  intro lower run
  let i : TypedInstr := .mk (.while_ label c (some step) body) info {}
  have go : Control.lane.run (lowerHooksOf lower) i t s = (some <$> run) t s := by
    cases label <;> simp only [i, run, Control.lane, Control.owns, Control.lowerOwned,
      Instr.desc, ↓reduceIte, Option.map_none, Option.map_some, Option.toList, Option.getD,
      List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.flatten_cons, List.flatten_nil,
      List.append_nil] <;> rfl
  change lowerWith (lanesWith L) i t s = run t s
  rw [Total.lowerWith_lanesWith_unfold]
  simp only [i, lowerDescWith, Instr.desc, lanesWith, List.forIn_cons, read, readThe,
    MonadReaderOf.read, MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure]
  erw [go]
  simp only [Functor.map, StateT.map]
  cases run t s <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Control
