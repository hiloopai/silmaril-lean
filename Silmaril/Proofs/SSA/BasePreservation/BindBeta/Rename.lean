module

public import Silmaril.Proofs.SSA.BasePreservation.BindBeta.Single

/-! Extend a section along an injective renaming. On skipped variables
use the ordinary weakening. This includes weakening through both binders
of a parallel continuation. -/

public section

namespace SSA.BasePreservation.BindBeta.Proofs

open Ref Nom SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Γ' Δ' : Ctx sig} {l : sig.LTy}
  {r s : RTm (model N) Γ l .reg} {A B : sig.Ty}

private theorem extend (ρ : Ren Γ Δ) (κ : Ren Γ' Δ') (σ : Subst Γ Γ')
    (τ : Subst Γ' Γ) (τ' : Subst Δ' Δ) (hi : ∀ X, Function.Injective (@ρ X))
    (h : σ.comp τ = Subst.id Γ)
    (free : ∀ X (x : Var Δ X), ∃ t : Tm sig .pure Δ' X, t.subst τ' = .var x)
    (comm : (Subst.ofRen κ).comp τ' = τ.comp (Subst.ofRen ρ)) :
    ∃ S : Subst Δ Δ', S.comp τ' = Subst.id Δ ∧
      σ.comp (Subst.ofRen κ) = (Subst.ofRen ρ).comp S := by
  have each (X) (x : Var Δ X) : ∃ t : Tm sig .pure Δ' X, t.subst τ' = .var x ∧
      ∀ y : Var Γ X, ρ y = x → (σ y).subst (Subst.ofRen κ) = t := by
    by_cases hx : ∃ y, ρ y = x
    · obtain ⟨y, rfl⟩ := hx
      refine ⟨(σ y).subst (Subst.ofRen κ), ?_, ?_⟩
      · rw [Tm.subst_subst, comm, ← Tm.subst_subst]
        have e : (σ y).subst τ = .var y := congrArg (fun u : Subst Γ Γ => u y) h
        rw [e, Tm.subst, Tm.up_pure]
        rfl
      · exact fun z he => hi X he ▸ rfl
    · obtain ⟨t, ht⟩ := free X x
      exact ⟨t, ht, fun y he => (hx ⟨y, he⟩).elim⟩
  choose S hs he using each
  refine ⟨S, ?_, ?_⟩
  · funext X x
    exact hs X x
  · funext X y
    simpa only [Subst.comp, Subst.ofRen, Tm.subst, Tm.up_pure] using he X (ρ y) y rfl

private theorem rename_body {ρ : Ren Γ Δ} {κ : Ren Γ' Δ'} {σ : Subst Γ Γ'} {S : Subst Δ Δ'}
    (h : σ.comp (Subst.ofRen κ) = (Subst.ofRen ρ).comp S) :
    (r.subst σ).ren κ = (r.ren ρ).subst S := by
  rw [← subst_ofRen, ← subst_ofRen, subst_subst, h, subst_subst]

private theorem rename_one (ρ : Ren Γ Δ) (hi : ∀ X, Function.Injective (@ρ X))
    (v : Tm sig .pure Γ A) (σ : Subst Γ (A :: Γ)) (h : σ.comp ((Subst.id Γ).cons v) = Subst.id Γ) :
    ∃ S : Subst Δ (A :: Δ), S.comp ((Subst.id Δ).cons (v.ren ρ)) = Subst.id Δ ∧
      (r.subst σ).ren ρ.lift = (r.ren ρ).subst S := by
  obtain ⟨S, hs, he⟩ := extend ρ ρ.lift σ ((Subst.id Γ).cons v) ((Subst.id Δ).cons (v.ren ρ)) hi h
    (fun _ x => ⟨.var (.s x), by rw [Tm.subst, Tm.up_pure]; rfl⟩) (by
      rw [← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id, Subst.cons_comp,
        Subst.id_comp, Tm.subst_ofRen])
  exact ⟨S, hs, rename_body he⟩

private theorem rename_two (ρ : Ren Γ Δ) (hi : ∀ X, Function.Injective (@ρ X))
    (v : Tm sig .pure Γ A) (w : Tm sig .pure Γ B) (σ : Subst Γ (B :: A :: Γ))
    (h : σ.comp (((Subst.id Γ).cons v).cons w) = Subst.id Γ) :
    ∃ S : Subst Δ (B :: A :: Δ), S.comp (((Subst.id Δ).cons (v.ren ρ)).cons (w.ren ρ)) = Subst.id Δ ∧
      (r.subst σ).ren ρ.lift.lift = (r.ren ρ).subst S := by
  obtain ⟨S, hs, he⟩ := extend ρ ρ.lift.lift σ (((Subst.id Γ).cons v).cons w)
    (((Subst.id Δ).cons (v.ren ρ)).cons (w.ren ρ)) hi h
    (fun _ x => ⟨.var (.s (.s x)), by rw [Tm.subst, Tm.up_pure]; rfl⟩) (by
      simp only [← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id, Subst.cons_comp,
        Subst.id_comp, Tm.subst_ofRen])
  exact ⟨S, hs, rename_body he⟩

theorem rename (c : Insert r s) (ρ : Ren Γ Δ) (hi : ∀ X, Function.Injective (@ρ X)) :
    Insert (r.ren ρ) (s.ren ρ) := by
  cases c with
  | let_ v σ h | arrow v σ h | inl v σ _ h | inr v σ _ h =>
    obtain ⟨S, hs, he⟩ := rename_one (r := r) ρ hi v σ h
    simp only [RTm.ren, he]
    first | exact .let_ _ _ hs | exact .arrow _ _ hs | exact .inl _ _ _ hs | exact .inr _ _ _ hs
  | pair v w σ h =>
    obtain ⟨S, hs, he⟩ := rename_two (r := r) ρ hi v w σ h
    simp only [RTm.ren, he]
    exact .pair _ _ _ hs

end SSA.BasePreservation.BindBeta.Proofs
