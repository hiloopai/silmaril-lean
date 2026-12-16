module

public import Silmaril.SSA.Krishnaswami9BA.Sig.ETmMap.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.ETmMap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ETmMap.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

variable {S S' : Sig}

namespace ETm

variable {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

variable (h : Sig.Hom S S')

/-- **The renaming along a morphism commutes with the renaming of variables.** -/
theorem map_ren (t : ETm S tid lck Γ L P) {ρ : Ren Γ Δ} {ρ' : Ren (h.ctx Γ) (h.ctx Δ)}
    (H : Ren.Over h ρ ρ') : (t.ren ρ).map h = (t.map h).ren ρ' :=
  proof_map_ren h t H

theorem map_wk (t : ETm S tid lck Γ L P) : (t.wk (B := B)).map h = (t.map h).wk :=
  proof_map_wk h t

/-- **The renaming along a morphism commutes with the substitution of values.** -/
theorem map_subst (t : ETm S tid lck Γ L P) {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)}
    (H : Subst.Over h σ σ') : (t.subst σ).map h = (t.map h).subst σ' :=
  proof_map_subst h t H

theorem map_subst₁ (e : ETm S tid lck (A :: Γ) L P) (v : Tm S .pure Γ A) :
    (e.subst₁ v).map h = (e.map h).subst₁ (v.map h) :=
  map_subst h e (Subst.Over.id.cons v)

theorem map_subst₂ (e : ETm S tid lck (B :: A :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (e.subst₂ v w).map h = (e.map h).subst₂ (v.map h) (w.map h) :=
  map_subst h e ((Subst.Over.id.cons v).cons w)

theorem map_substTop (e : ETm S tid lck (A' :: Γ) L P) (v : Tm S .pure (A :: Γ) A') :
    (e.substTop v).map h = (e.map h).substTop (v.map h) :=
  map_subst h e (Subst.Over.wk.cons v)

theorem map_subst_pair (e : ETm S tid lck (.prod A B :: Γ) L P) :
    (e.subst Subst.pair).map h = (e.map h).subst Subst.pair :=
  map_subst h e Subst.Over.pair

/-- **The renaming along a morphism commutes with the substitution for the stoup.** -/
theorem map_ssubst (u : ETm S tid lck Γ L P) (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (u.ssubst θ).map h = (u.map h).ssubst (θ.map h) :=
  proof_map_ssubst h u θ

/-- The renaming along a morphism keeps purity. -/
theorem Pure.map {u : ETm S tid lck Γ L P} (hu : u.Pure) : (u.map h).Pure :=
  Pure.proof_map h hu

end ETm

end SSA
