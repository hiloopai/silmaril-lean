module

public import Silmaril.SSA.Krishnaswami9BA.Sig.ETmMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/LTmMap.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# The renaming of the terms of λ_lab along a morphism of signatures
(notes/concurrent/model.md 5.14, theorems.md (X5); plan decision 53)

The same as `Sig/ETmMap` and `Sig/Transport`, for the terms `LTm` of λ_lab, which have no thread
former and no axiom.

* `LTm.castHead`, `LTm.map h`: **the renaming of a term of λ_lab along a morphism.**
* `LTm.map_ren`, `LTm.map_subst`, `LTm.map_ssubst`, and the forms `map_wk`, `map_subst₁`,
  `map_subst₂`, `map_substTop`, `map_subst_pair`; `LTm.Pure.map`.
* `LTm.toE_map`: **the renaming commutes with the inclusion in the erased terms**:
  `⌈h u⌉ = h ⌈u⌉`.  `ETm.toL_map`: an erased term that is a term of λ_lab is renamed to one.
* `LEqv.map`: **(X5) for λ_lab**: an equation of λ_lab goes along a morphism.
-/

@[expose] public section

namespace SSA

variable {S S' : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

/-! ## Casts -/

/-- A term of λ_lab at an equal type of its newest variable. -/
def castHead (e : A = A') (t : LTm S (A :: Γ) L P) : LTm S (A' :: Γ) L P :=
  e ▸ t

@[simp]
theorem castHead_rfl (t : LTm S (A :: Γ) L P) : castHead rfl t = t := rfl

theorem castHead_ren_lift (e : A = A') (t : LTm S (A :: Γ) L P) (ρ : Ren Γ Δ) :
    (castHead e t).ren ρ.lift = castHead e (t.ren ρ.lift) := by
  subst e
  rfl

theorem castHead_subst_lift (e : A = A') (t : LTm S (A :: Γ) L P) (σ : Subst Γ Δ) :
    (castHead e t).subst σ.lift = castHead e (t.subst σ.lift) := by
  subst e
  rfl

theorem castHead_ssubst_wk (e : A = A') (t : LTm S (A :: Γ) L P)
    (θ : LTm S Γ L₀ (.lab L)) :
    (castHead e t).ssubst θ.wk = castHead e (t.ssubst θ.wk) := by
  subst e
  rfl

theorem castHead_wk (e : A = A') (t : LTm S Γ L P) :
    castHead e (t.wk (B := A)) = t.wk := by
  subst e
  rfl

theorem Pure.castHead (e : A = A') {t : LTm S (A :: Γ) L P} (h : t.Pure) :
    (LTm.castHead e t).Pure := by
  subst e
  exact h

/-! ## The renaming -/

/-- **The renaming of a term of λ_lab along a morphism of signatures.** -/
def map (h : Sig.Hom S S') : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    LTm S' (h.ctx Γ) (h.lty L) (h.cty P)
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (t.map h)
  | _, _, _, .snd t => .snd (t.map h)
  | _, _, _, .pair t s => .pair (t.map h) (s.map h)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (r.map h)
  | _, _, _, .fix s t => .fix (s.map h) (t.map h)
  | _, _, _, .app t v => .app (t.map h) (v.map h)
  | _, _, _, .let_ v r => .let_ (v.map h) (r.map h)
  | _, _, _, .op f v r =>
    .op (h.eop f) (Tm.castTy (h.esrc f).symm (v.map h)) (castHead (h.etrg f).symm (r.map h))
  | _, _, _, .letpair v r => .letpair (v.map h) (r.map h)
  | _, _, _, .case v r₁ r₂ => .case (v.map h) (r₁.map h) (r₂.map h)
  | _, _, _, .abort v => .abort (v.map h)
  | _, _, _, .slet t u => .slet (t.map h) (u.map h)

end LTm

end SSA
