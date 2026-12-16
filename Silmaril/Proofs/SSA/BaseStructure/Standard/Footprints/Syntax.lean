module

public import Silmaril.SSA.BaseStructure.Standard.Footprints.Defs

/-! From whole-program footprint bounds to checks on individual inferences. -/

public section

namespace SSA.BaseStructure.Standard.Proofs.Footprints

open Ref Nom SSA.Std BasePreservation.Escape Standard.Footprints
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {l : sig.LTy} {k : sig.CTy} {j : Site.J N}

theorem from_heap (h : On (specs N) (HeapTypicality.effects N) HeapRule j) : Checked j := by
  apply induction_step (motive := Checked) _ h
  intro c i hc hs
  refine .infer ?_ hs (fun _ k => k.2)
  cases c <;> first | exact trivial | contradiction

private theorem term_id (r : RTm (model N) Γ l k) :
    r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id]

theorem der (d : Checked j) : Proven j := by
  induction d with
  | infer _ hs _ ih =>
    exact toDer (stepOn (R := fun _ => True) trivial (step_mono (fun i h => toOn (ih i h)) hs))
  | region _ h | readOnly _ _ h | label _ h =>
    simpa only [LTyR.substS_id, Assn.substS_id, term_id] using h (Subst.id _)

theorem owned_subst {P : Assn (model N) Γ} (h : Owned P) (σ : Subst Γ Δ) : Owned (P.substS σ) :=
  fun δ w hw => (h _ w hw).trans (supp_substEnv σ δ)

theorem known_subst {Q : Assn (model N) (A :: Γ)} (h : Known Q) (σ : Subst Γ Δ) :
    Known (Q.substS σ.lift) := by
  intro δ a w hw
  change w ∈ Q.sat ((model N).substEnv σ.lift (δ, a)) at hw
  rw [Model.substEnv_lift] at hw
  obtain ⟨ha, hw⟩ := h _ _ _ hw
  exact ⟨ha.trans (supp_substEnv σ δ), hw.trans (supp_substEnv σ δ)⟩

theorem bounded_subst {r : RTm (model N) Γ l k} (h : Bounded r) (σ : Subst Γ Δ) :
    Bounded (r.subst σ) := by
  induction r generalizing Δ with
  | inhale _ _ _ ih => exact ⟨known_subst h.1 σ, ih h.2 σ.lift⟩
  | observe _ _ _ ih => exact ⟨owned_subst h.1 σ.lift, ih h.2 σ.lift⟩
  | par _ _ _ i j k => exact ⟨i h.1 σ, j h.2.1 σ, k h.2.2 σ.lift.lift⟩
  | _ => simp_all [RTm.subst, Bounded]

private theorem bounded_wk {r : RTm (model N) Γ l k} (h : Bounded r) : Bounded (r.wk (A := A)) := by
  rw [wk_eq_subst]
  exact bounded_subst h _

private def Test : Site.J N → Prop
  | .reg _ _ r _ _ => Bounded r
  | .lab _ _ t _ => Bounded t
  | .eqReg .. | .eqLab .. => False

private theorem introStep {b : Rule} (_ : NoTransfer b)
    (ok : Local b j) (s : Step (specs N) (HeapTypicality.effects N) Checked b j) : Checked j :=
  .infer ok s (fun _ a => a)

private theorem certify (d : On (specs N) (HeapTypicality.effects N) NoTransfer j) :
    Test j → Checked j := by
  induction d with
  | eqEffectReg h => exact (h.1 rfl).elim
  | eqEffectLab h => exact (h.2 rfl).elim
  | _ =>
    intro h
    first
    | exact False.elim h
    | refine introStep ‹NoTransfer _› (by first | exact trivial | exact h.1) ?_
      rule_by_tag SSA.BaseStructure.Step <;> first
        | assumption
        | apply_assumption
          first | exact h | exact h.1 | exact h.2 | exact h.2.1 | exact h.2.2
                | exact bounded_wk h | exact bounded_wk h.2

theorem region {L : LTyR (model N) Γ l} {m r P ε}
    (d : On (specs N) (HeapTypicality.effects N) NoTransfer (.reg m L r P ε))
    (h : Bounded r) : Checked (.reg m L r P ε) := certify d h

theorem label {L : LTyR (model N) Γ l} {a : sig.LTy} {M : LTyR (model N) Γ a} {m t}
    (d : On (specs N) (HeapTypicality.effects N) NoTransfer (.lab m L t M))
    (h : Bounded t) : Checked (.lab m L t M) := certify d h

end SSA.BaseStructure.Standard.Proofs.Footprints
