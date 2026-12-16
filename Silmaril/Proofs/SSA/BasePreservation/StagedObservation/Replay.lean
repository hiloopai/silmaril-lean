module

public import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Bind

/-! Replay a region typing and derive the comparison at the same time.
An ordinary action has a congruence. When `opFresh` is allowed the
pass stops at allocation, so no fresh congruence needs to be assumed. -/

public section
namespace SSA.BasePreservation.StagedObservation.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {ε : Fx} {m : Mode} {b : Bool} {R : Rule → Prop}

private def Done (b : Bool) : Site.J N → Prop
  | .reg m L r P ε => Proven (.reg m L (stage b r) P ε) ∧ Proven (.eqReg L r (stage b r) P)
  | _ => True

private theorem same (d : Proven (.reg m L r P ε)) (eq : stage b r = r) :
    Done b (.reg m L r P ε) := by
  simp only [Done, eq]
  exact ⟨d, .reflReg (toMode_reg d (Mode.Below.part _))⟩

local notation "E" => HeapTypicality.effects N

private theorem play {j : Site.J N} (ok : R .opFresh → b = false)
    (d : On (specs N) E R j) : Done b j := by
  induction d with
  | observe _ e hf _ h =>
    obtain ⟨x, a⟩ := atWitness e hf h.1
    exact ⟨x, .transReg (.congObserve e hf h.2) a⟩
  | op v₀ v e d h =>
    simp only [Done, stage]
    split
    · have a := toDer (On.op v₀ v e d)
      exact ⟨a, .reflReg (toMode_reg a (Mode.Below.part _))⟩
    · exact ⟨.op v e h.1, .congOp e (fun _ => rfl) h.2⟩
  | opFresh a v e hf d _ =>
    refine same (toDer (On.opFresh a v e hf d)) ?_
    cases hf
    rw [ok a, stage]
    rfl
  | sletReg _ t _ _ h =>
    exact ⟨.sletReg (toDer t) h.1, .congSletReg (.reflLab (toMode_lab (toDer t) (Mode.Below.part _))) h.2⟩
  | app a t v e _ => exact same (toDer (.app a t v e)) rfl
  | abort a v => exact same (toDer (.abort a v)) rfl
  | par a x y f g r _ _ _ => exact same (toDer (.par a x y f g r)) rfl
  | let_ _ _ h => exact ⟨.let_ h.1, .congLet (fun _ => rfl) h.2⟩
  | letpair _ _ h => exact ⟨.letpair h.1, .congLetpair (fun _ => rfl) h.2⟩
  | case _ _ _ h k => exact ⟨.case h.1 k.1, .congCase (fun _ => rfl) h.2 k.2⟩
  | inhale _ _ h => exact ⟨.inhale h.1, .congInhale h.2⟩
  | inhaleTotal _ a _ h => exact ⟨.inhaleTotal a h.1, .congInhale h.2⟩
  | exhale _ e a _ h => exact ⟨.exhale e a h.1, .congExhale e a h.2⟩
  | new _ _ h => exact ⟨.new h.1, .congNew h.2⟩
  | newInhaleTotal _ a _ h =>
    refine ⟨.newInhaleTotal a h.1, .congNew (.congInhale (.conseqEq h.2 ?_))⟩
    exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
  | refillTotal _ e a c _ h =>
    refine ⟨.refillTotal e a c h.1, .congExhale e a (.congInhale (.conseqEq h.2 ?_))⟩
    exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
  | bot => exact ⟨.bot, .botEq _ _⟩
  | conseq _ _ a h => exact ⟨.conseq h.1 a, .conseqEq h.2 a⟩
  | narrowReg _ _ a h => exact ⟨.narrowReg h.1 a, .narrowEq h.2 a⟩
  | frameReg _ _ F h => exact ⟨.frameReg h.1 F, .frameEq h.2 F⟩
  | exReg _ _ h =>
    simp only [Done, weaken] at h
    exact ⟨.exReg h.1, .exEq h.2⟩
  | or _ _ _ h k => exact ⟨.or h.1 k.1, .orEq h.2 k.2⟩
  | roInv _ d hr G F δ h => exact ChangeExits.invariant (toDer d) h.1 h.2 hr δ
  | eqEffectReg _ _ e a h _ _ => exact ⟨.eqEffectReg h.1 (h.2.symmReg.transReg (toDer e)) (toDer a), h.2⟩
  | subEffectReg _ _ a h => exact ⟨.subEffectReg h.1 a, h.2⟩
  | thenReg _ _ δ h => exact ⟨.thenReg h.1 δ, .effEq h.2 (LTyR.set_seq _ _ _).symm⟩
  | forgetReg _ _ h => exact ⟨.forgetReg h.1, h.2⟩
  | _ => exact trivial

theorem applyStage (ok : R .opFresh → b = false) (d : On (specs N) E R (.reg m L r P ε)) :
    Proven (.reg m L (stage b r) P ε) ∧ Proven (.eqReg L r (stage b r) P) :=
  play ok d

end SSA.BasePreservation.StagedObservation.Proofs
