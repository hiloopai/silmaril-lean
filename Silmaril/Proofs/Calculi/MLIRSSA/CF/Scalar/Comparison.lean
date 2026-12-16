module

public import Silmaril.Calculi.MLIRSSA.CF.Scalar.Defs
import Silmaril.SSA.MLIR.CF.SwitchAssert.Denotation.Thms
import Silmaril.SSA.MLIR.CF.SwitchAssert.Thms

public section

namespace Silmaril.Proofs.MLIRSSA.CF.Scalar

open Silmaril.MLIRSSA.CF Silmaril.MLIRSSA.CF.Scalar
open MLIR.Arith (Env)
open MLIR.CF.SwitchAssert (Cfg Outcome)
open SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)
open SSA.SeaOfNodes.Loop.MLIR.CF.Institution (Profile TargetProgram TargetSentence observe observeCfg)

variable {B : Profile}

theorem mem_observe (g : TargetProgram B) (x : Env B.inputs) (v : Outcome [B.result]) :
    v ∈ observe g x ↔ ∃ y, returns evalOp (program g).2 x y ∧ .returned y = v := by
  unfold observe observeCfg returns program
  simp only [Cfg.mem_denotePart_iff, Cfg.embed_run, Option.map_eq_some_iff, Relabel.run]
  constructor
  · rintro ⟨n, y, h, hv⟩
    exact ⟨y, ⟨n, h⟩, hv⟩
  · rintro ⟨y, ⟨n, h⟩, hv⟩
    exact ⟨n, y, h, hv⟩

theorem mem_returned (g : TargetProgram B) (x : Env B.inputs) (y : Env [B.result]) :
    .returned y ∈ observe g x ↔ returns evalOp (program g).2 x y := by
  simp only [mem_observe, Outcome.returned.injEq, exists_eq_right]

theorem defined (g : TargetProgram B) (x : Env B.inputs) :
    (observe g x).Dom ↔ ∃ y, returns evalOp (program g).2 x y := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨y, hy, _⟩ := (mem_observe g x v).mp h
    exact ⟨y, hy⟩
  · rintro ⟨y, h⟩
    exact ⟨.returned y, (mem_returned g x y).mpr h⟩

theorem same (g h : TargetProgram B) :
    (∀ x, observe g x = observe h x) ↔
      returns evalOp (program g).2 = returns evalOp (program h).2 := by
  constructor
  · intro he
    funext x y
    erw [← mem_returned, ← mem_returned, he x]
  · intro he x
    exact Part.ext fun v => by rw [mem_observe, mem_observe, he]

theorem satisfaction (p : Presentation) (s : TargetSentence B) :
    holds (translate p s) ↔ s.Holds := by
  cases s with
  | equation g h =>
    simp only [holds, translate, TargetSentence.Holds, Presentation.observe_compile]
    exact (Presentation.encoded_injective evalOp).eq_iff.trans (same g h).symm
  | terminates g =>
    simp only [holds, translate, TargetSentence.Holds, Presentation.observe_compile,
      Presentation.encoded, model, true_and, (wordPacket_injective evalOp).eq_iff,
      exists_eq_right, defined]

end Silmaril.Proofs.MLIRSSA.CF.Scalar
