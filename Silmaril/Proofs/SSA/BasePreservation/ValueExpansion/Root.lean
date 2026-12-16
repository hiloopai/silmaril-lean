module

public import Silmaril.Proofs.SSA.BasePreservation.ValueExpansion.Graph

/-! Introduce all five value binders. The inactive branch of a
sum elimination need not be embedded or have an inhabited typing. -/

public section

namespace SSA.BasePreservation.ValueExpansion.Proofs
open Ref SSA.Std BaseStructure Escape Conservativity.Sequential RootBeta

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
  {L : LTyR (model N) Γ l} {m : Mode} {P : Assn (model N) Γ} {ε : Fx}

theorem left {u : Reg sig (A :: Γ) l} (s : RTm (model N) (B :: Γ) l .reg) {v : Tm sig .pure Γ A}
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L (.case (.inl v) (embed (model N) u) s) P ε) := by
  refine .subEffectReg (.case (ε := ε) (ε' := Fx.one) (.conseq (one d) ?_) (.conseq .bot ?_))
    (Fx.le_both (Fx.le_refl _) (Fx.one_le _))
  · rintro ⟨γ, x⟩ w ⟨hp, hv⟩
    simp only [Assn.inlTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
    exact ⟨hp, (Sum.inl.inj hv).symm⟩
  · rintro ⟨γ, x⟩ w ⟨_, hv⟩
    simp only [Assn.inrTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
    exact (Sum.inl_ne_inr hv).elim

theorem right {u : Reg sig (B :: Γ) l} (s : RTm (model N) (A :: Γ) l .reg) {v : Tm sig .pure Γ B}
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L (.case (.inr v) s (embed (model N) u)) P ε) := by
  refine .subEffectReg (.case (ε := Fx.one) (ε' := ε) (.conseq .bot ?_) (.conseq (one d) ?_))
    (Fx.le_both (Fx.one_le _) (Fx.le_refl _))
  · rintro ⟨γ, x⟩ w ⟨_, hv⟩
    simp only [Assn.inlTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
    exact (Sum.inl_ne_inr hv.symm).elim
  · rintro ⟨γ, x⟩ w ⟨hp, hv⟩
    simp only [Assn.inrTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
    exact ⟨hp, (Sum.inr.inj hv).symm⟩

variable {u : Reg sig Γ l} {r s : RTm (model N) Γ l .reg}

private theorem back (b : ValueStep r s) (h : embed (model N) u = r) (d : Proven (.reg m L s P ε)) :
    Proven (.reg m L r P ε) := by
  cases b with
  | arrow =>
    cases u <;> simp only [embed] at h <;> try cases h
    rename_i t
    cases t <;> simp only [embed] at h <;> cases h
    exact .conseq (.app (.lam (one d)) _ (Fx.le_refl _)) (fun _ _ a => ⟨a, rfl⟩)
  | value c hv =>
    cases c <;> cases u <;> simp only [embed] at h <;> cases h
    case value.let_.let_ => exact .let_ (one d)
    case value.prod.letpair => exact .letpair (two d)
    case value.inl.case => exact left _ d
    case value.inr.case => exact right _ d
    case value.slet.slet => exact hv.elim

theorem expand (b : ValueStep (embed (model N) u) s) (d : Proven (.reg m L s P ε)) :
    Proven (.reg m L (embed (model N) u) P ε) ∧ Proven (.eqReg L (embed (model N) u) s P) := by
  have h := back b rfl d
  exact ⟨h, (b.contract h).2⟩

end SSA.BasePreservation.ValueExpansion.Proofs
