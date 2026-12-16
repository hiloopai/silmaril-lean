module

public import Silmaril.SSA.Krishnaswami599.Sig.LTmMap.Defs
import Silmaril.Proofs.SSA.Krishnaswami599.Sig.LTmMap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/LTmMap.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

variable {S S' : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

variable (h : Sig.Hom S S')

/-- **The renaming along a morphism commutes with the renaming of variables.** -/
theorem map_ren (t : LTm S Γ L P) {ρ : Ren Γ Δ} {ρ' : Ren (h.ctx Γ) (h.ctx Δ)}
    (H : Ren.Over h ρ ρ') : (t.ren ρ).map h = (t.map h).ren ρ' :=
  proof_map_ren h t H

theorem map_wk (t : LTm S Γ L P) : (t.wk (B := B)).map h = (t.map h).wk :=
  proof_map_wk h t

/-- **The renaming along a morphism commutes with the substitution of values.** -/
theorem map_subst (t : LTm S Γ L P) {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)}
    (H : Subst.Over h σ σ') : (t.subst σ).map h = (t.map h).subst σ' :=
  proof_map_subst h t H

theorem map_subst₁ (e : LTm S (A :: Γ) L P) (v : Tm S .pure Γ A) :
    (e.subst₁ v).map h = (e.map h).subst₁ (v.map h) :=
  proof_map_subst₁ h e v

theorem map_subst₂ (e : LTm S (B :: A :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (e.subst₂ v w).map h = (e.map h).subst₂ (v.map h) (w.map h) :=
  proof_map_subst₂ h e v w

theorem map_substTop (e : LTm S (A' :: Γ) L P) (v : Tm S .pure (A :: Γ) A') :
    (e.substTop v).map h = (e.map h).substTop (v.map h) :=
  proof_map_substTop h e v

theorem map_subst_pair (e : LTm S (.prod A B :: Γ) L P) :
    (e.subst Subst.pair).map h = (e.map h).subst Subst.pair :=
  proof_map_subst_pair h e

/-- **The renaming along a morphism commutes with the substitution for the stoup.** -/
theorem map_ssubst (u : LTm S Γ L P) (θ : LTm S Γ L₀ (.lab L)) :
    (u.ssubst θ).map h = (u.map h).ssubst (θ.map h) :=
  proof_map_ssubst h u θ

/-- The renaming along a morphism keeps purity. -/
theorem Pure.map {u : LTm S Γ L P} (hu : u.Pure) : (u.map h).Pure :=
  Pure.proof_map h hu

/-- The inclusion in the erased terms of a cast. -/
theorem toE_castHead {tid lck : S.Base} (e : A = A') (t : LTm S (A :: Γ) L P) :
    (castHead e t).toE tid lck = ETm.castHead e (t.toE tid lck) :=
  proof_toE_castHead e t

/-- **The renaming commutes with the inclusion of λ_lab in the erased terms.** -/
theorem toE_map (tid lck : S.Base) (u : LTm S Γ L P) :
    (u.map h).toE (h.base tid) (h.base lck) = (u.toE tid lck).map h :=
  proof_toE_map h tid lck u

end LTm

/-- An erased term that is a term of λ_lab is renamed to the renaming of that term. -/
theorem ETm.toL_map (h : Sig.Hom S S') {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    {e : ETm S tid lck Γ L P} {u : LTm S Γ L P} (he : e.toL = some u) :
    (e.map h).toL = some (u.map h) := by
  rw [ETm.toL_eq_some he, ← LTm.toE_map, ETm.toL_toE]

namespace LEqv

variable {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A A' : S.Ty}

theorem castHead (e : A = A') {u u' : LTm S (A :: Γ) L P} (H : LEqv u u') :
    LEqv (LTm.castHead e u) (LTm.castHead e u') :=
  proof_castHead e H

/-- **(X5), for the terms of λ_lab.**  An equation of λ_lab goes along a morphism of signatures to
an equation between the images. -/
theorem map (h : Sig.Hom S S') {u u' : LTm S Γ L P} (H : LEqv u u') :
    LEqv (u.map h) (u'.map h) :=
  proof_map h H

end LEqv

end SSA
