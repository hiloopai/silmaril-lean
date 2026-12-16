module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Hom.Thms
public import Silmaril.SSA.Krishnaswami9BA.Sig.EEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ETmMap.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The renaming of erased terms along a morphism of signatures
(notes/concurrent/model.md 5.14, theorems.md (X5); plan decision 53)

* `ETm.castHead`: an erased term at an equal type of its newest variable.  `ETm.castNames`: at
  equal base types of thread names and of lock names.
* `ETm.map h`: **the renaming of an erased term along a morphism `h`**: each action goes to its
  image, each type to its image, every former to itself.
* `ETm.map_ren`, `ETm.map_subst`, `ETm.map_ssubst`: **it commutes with the renaming of variables,
  with the substitution of values and with the substitution for the stoup**; `ETm.map_wk`,
  `ETm.map_subst₁`, `ETm.map_subst₂`, `ETm.map_substTop`, `ETm.map_subst_pair`.
* `ETm.Pure.map`: it keeps purity.

The choice, the laws of `flip` and (X5) along a morphism are in `Sig/Transport`; the two laws of a
functor are in `Sig/Functor`.
-/

@[expose] public section

namespace SSA

variable {S S' : Sig}

namespace ETm

variable {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

/-! ## Casts -/

/-- An erased term at an equal type of its newest variable. -/
def castHead (e : A = A') (t : ETm S tid lck (A :: Γ) L P) : ETm S tid lck (A' :: Γ) L P :=
  e ▸ t

@[simp]
theorem castHead_rfl (t : ETm S tid lck (A :: Γ) L P) : castHead rfl t = t := rfl

theorem castHead_ren_lift (e : A = A') (t : ETm S tid lck (A :: Γ) L P) (ρ : Ren Γ Δ) :
    (castHead e t).ren ρ.lift = castHead e (t.ren ρ.lift) := by
  subst e
  rfl

theorem castHead_subst_lift (e : A = A') (t : ETm S tid lck (A :: Γ) L P) (σ : Subst Γ Δ) :
    (castHead e t).subst σ.lift = castHead e (t.subst σ.lift) := by
  subst e
  rfl

theorem castHead_ssubst_wk (e : A = A') (t : ETm S tid lck (A :: Γ) L P)
    (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (castHead e t).ssubst θ.wk = castHead e (t.ssubst θ.wk) := by
  subst e
  rfl

theorem castHead_wk (e : A = A') (t : ETm S tid lck Γ L P) :
    castHead e (t.wk (B := A)) = t.wk := by
  subst e
  rfl

theorem Pure.castHead (e : A = A') {t : ETm S tid lck (A :: Γ) L P} (h : t.Pure) :
    (ETm.castHead e t).Pure := by
  subst e
  exact h

/-- An erased term at equal base types of thread names and of lock names. -/
def castNames {tid' lck' : S.Base} (ht : tid = tid') (hl : lck = lck')
    (t : ETm S tid lck Γ L P) : ETm S tid' lck' Γ L P :=
  ht ▸ hl ▸ t

@[simp]
theorem castNames_rfl (t : ETm S tid lck Γ L P) : castNames rfl rfl t = t := rfl

/-! ## The renaming -/

/-- **The renaming of an erased term along a morphism of signatures.** -/
def map (h : Sig.Hom S S') : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm S tid lck Γ L P →
    ETm S' (h.base tid) (h.base lck) (h.ctx Γ) (h.lty L) (h.cty P)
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
  | _, _, _, .fork c r => .fork (c.map h) (r.map h)
  | _, _, _, .join v r => .join (v.map h) (r.map h)
  | _, _, _, .detach v r => .detach (v.map h) (r.map h)
  | _, _, _, .newlock r => .newlock (r.map h)
  | _, _, _, .acquire v r => .acquire (v.map h) (r.map h)
  | _, _, _, .release v r => .release (v.map h) (r.map h)
  | _, _, _, .destroy v r => .destroy (v.map h) (r.map h)

end ETm

end SSA
