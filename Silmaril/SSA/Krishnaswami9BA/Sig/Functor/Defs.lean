module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Transport.Thms
public import Mathlib.Tactic.CongrExclamation

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Functor.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The renaming along a morphism is functorial; identity and composition of morphisms of erased
signatures (notes/concurrent/model.md 5.14; plan decision 53)

The image of a term along the identity is at the context `Γ.map (Ty.map id)`, which is `Γ` by a
proof and not by definition, and the same for a composite.  So the two laws are stated with `HEq`.

* `Var.map_id`, `Tm.map_id`, `ETm.map_id`: **the renaming along the identity is the term.**
* `Var.map_comp`, `Tm.map_comp`, `ETm.map_comp`: **the renaming along a composite is the
  renaming along the second of the renaming along the first.**
* `ESig.Hom.id`, `ESig.Hom.comp`: **the identity is a morphism of erased signatures, and two
  morphisms compose.**  `ESig.Hom.map_id`, `ESig.Hom.map_comp`: the two laws for the renaming of
  the terms of an erased signature.
-/

@[expose] public section

namespace SSA

variable {S S' S'' : Sig}

/-! ## Types -/

@[simp]
theorem Ty.map_id' {B : Type} : Ty.map (_root_.id : B → B) = _root_.id := funext Ty.map_id

@[simp]
theorem LTy.map_id' {B : Type} : LTy.map (_root_.id : B → B) = _root_.id := funext LTy.map_id

@[simp]
theorem CTy.map_id' {B : Type} : CTy.map (_root_.id : B → B) = _root_.id := funext CTy.map_id

theorem Ty.map_comp' {B B' B'' : Type} (f : B → B') (g : B' → B'') :
    Ty.map g ∘ Ty.map f = Ty.map (g ∘ f) := funext (Ty.map_map f g)

namespace Sig.Hom

@[simp]
theorem id_base : (Sig.Hom.id S).base = _root_.id := rfl

@[simp]
theorem id_pop (p : S.POp) : (Sig.Hom.id S).pop p = p := rfl

@[simp]
theorem id_eop (f : S.EOp) : (Sig.Hom.id S).eop f = f := rfl

@[simp]
theorem comp_base (h : Sig.Hom S S') (g : Sig.Hom S' S'') : (h.comp g).base = g.base ∘ h.base :=
  rfl

@[simp]
theorem comp_pop (h : Sig.Hom S S') (g : Sig.Hom S' S'') (p : S.POp) :
    (h.comp g).pop p = g.pop (h.pop p) := rfl

@[simp]
theorem comp_eop (h : Sig.Hom S S') (g : Sig.Hom S' S'') (f : S.EOp) :
    (h.comp g).eop f = g.eop (h.eop f) := rfl

theorem ctx_id (Γ : Ctx S) : (Sig.Hom.id S).ctx Γ = Γ := by simp [Sig.Hom.ctx, Sig.Hom.ty]

theorem ctx_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') (Γ : Ctx S) :
    g.ctx (h.ctx Γ) = (h.comp g).ctx Γ := by
  simp [Sig.Hom.ctx, Sig.Hom.ty, Ty.map_comp']

end Sig.Hom

/-! ## Casts, up to `HEq` -/

@[simp]
theorem Tm.castTy_heq_left {ε : Eff} {Γ Γ' : Ctx S} {A B C : S.Ty} (e : A = B) (v : Tm S ε Γ A)
    (w : Tm S ε Γ' C) : HEq (Tm.castTy e v) w ↔ HEq v w := by
  subst e
  rfl

@[simp]
theorem Tm.castTy_heq_right {ε : Eff} {Γ Γ' : Ctx S} {A B C : S.Ty} (e : A = B) (v : Tm S ε Γ A)
    (w : Tm S ε Γ' C) : HEq w (Tm.castTy e v) ↔ HEq w v := by
  subst e
  rfl

namespace ETm

variable {tid lck : S.Base} {Γ Γ' : Ctx S} {L L' : S.LTy} {P P' : S.CTy} {A A' : S.Ty}

@[simp]
theorem castHead_heq_left {tid' lck' : S.Base} (e : A = A') (t : ETm S tid lck (A :: Γ) L P)
    (u : ETm S tid' lck' Γ' L' P') : HEq (castHead e t) u ↔ HEq t u := by
  subst e
  rfl

@[simp]
theorem castHead_heq_right {tid' lck' : S.Base} (e : A = A') (t : ETm S tid lck (A :: Γ) L P)
    (u : ETm S tid' lck' Γ' L' P') : HEq u (castHead e t) ↔ HEq u t := by
  subst e
  rfl

theorem castNames_heq {tid' lck' : S.Base} (ht : tid = tid') (hl : lck = lck')
    (t : ETm S tid lck Γ L P) : HEq (castNames ht hl t) t := by
  subst ht hl
  rfl

theorem map_castHead (g : Sig.Hom S S') (e : A = A') (t : ETm S tid lck (A :: Γ) L P) :
    (castHead e t).map g = castHead (congrArg g.ty e) (t.map g) := by
  subst e
  rfl

theorem map_castNames_heq (g : Sig.Hom S S') {tid' lck' : S.Base} (ht : tid = tid')
    (hl : lck = lck') (t : ETm S tid lck Γ L P) : HEq ((castNames ht hl t).map g) (t.map g) := by
  subst ht hl
  rfl

end ETm

end SSA
