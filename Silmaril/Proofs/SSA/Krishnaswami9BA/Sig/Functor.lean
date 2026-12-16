module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Transport.Thms
public import Mathlib.Tactic.CongrExclamation

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Functor.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

public section

set_option linter.unusedSimpArgs false

namespace SSA

variable {S S' S'' : Sig}

@[local simp]
theorem Ty.proof_map_id' {B : Type} : Ty.map (_root_.id : B → B) = _root_.id := funext Ty.map_id

@[local simp]
theorem LTy.proof_map_id' {B : Type} : LTy.map (_root_.id : B → B) = _root_.id := funext LTy.map_id

@[local simp]
theorem CTy.proof_map_id' {B : Type} : CTy.map (_root_.id : B → B) = _root_.id := funext CTy.map_id

namespace Sig.Hom

@[local simp]
theorem proof_id_base : (Sig.Hom.id S).base = _root_.id := rfl

@[local simp]
theorem proof_id_pop (p : S.POp) : (Sig.Hom.id S).pop p = p := rfl

@[local simp]
theorem proof_id_eop (f : S.EOp) : (Sig.Hom.id S).eop f = f := rfl

@[local simp]
theorem proof_comp_base (h : Sig.Hom S S') (g : Sig.Hom S' S'') : (h.comp g).base = g.base ∘ h.base :=
  rfl

@[local simp]
theorem proof_comp_pop (h : Sig.Hom S S') (g : Sig.Hom S' S'') (p : S.POp) :
    (h.comp g).pop p = g.pop (h.pop p) := rfl

@[local simp]
theorem proof_comp_eop (h : Sig.Hom S S') (g : Sig.Hom S' S'') (f : S.EOp) :
    (h.comp g).eop f = g.eop (h.eop f) := rfl

end Sig.Hom

@[local simp]
theorem Tm.proof_castTy_heq_left {ε : Eff} {Γ Γ' : Ctx S} {A B C : S.Ty} (e : A = B) (v : Tm S ε Γ A)
    (w : Tm S ε Γ' C) : HEq (Tm.castTy e v) w ↔ HEq v w := by
  subst e
  rfl

@[local simp]
theorem Tm.proof_castTy_heq_right {ε : Eff} {Γ Γ' : Ctx S} {A B C : S.Ty} (e : A = B) (v : Tm S ε Γ A)
    (w : Tm S ε Γ' C) : HEq w (Tm.castTy e v) ↔ HEq w v := by
  subst e
  rfl

namespace ETm

variable {tid lck : S.Base} {Γ Γ' : Ctx S} {L L' : S.LTy} {P P' : S.CTy} {A A' : S.Ty}

@[local simp]
theorem proof_castHead_heq_left {tid' lck' : S.Base} (e : A = A') (t : ETm S tid lck (A :: Γ) L P)
    (u : ETm S tid' lck' Γ' L' P') : HEq (castHead e t) u ↔ HEq t u := by
  subst e
  rfl

@[local simp]
theorem proof_castHead_heq_right {tid' lck' : S.Base} (e : A = A') (t : ETm S tid lck (A :: Γ) L P)
    (u : ETm S tid' lck' Γ' L' P') : HEq u (castHead e t) ↔ HEq u t := by
  subst e
  rfl

end ETm

/-- The step of each case below: unfold the renaming, take the casts away, compare the two
formers, and close what is left by the hypotheses of induction and the laws of the types. -/
local macro "hmap" : tactic =>
  `(tactic| (
    simp only [ETm.map, Tm.map, Var.map, Tm.map_castTy, ETm.map_castHead, Tm.castTy_heq_left, Tm.castTy_heq_right,
      ETm.castHead_heq_left, ETm.castHead_heq_right]
    congr! 1 <;>
      first
        | assumption
        | (simp only [Tm.castTy_heq_left, Tm.castTy_heq_right, ETm.castHead_heq_left,
            ETm.castHead_heq_right]; assumption)
        | simp [Sig.Hom.ctx, Sig.Hom.ty, Sig.Hom.lty, Sig.Hom.cty, Ty.map_comp', Ty.map_map,
            LTy.map_map, CTy.map_map]))

theorem Var.proof_map_id {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) : HEq (x.map (Sig.Hom.id S)) x := by
  induction x <;> hmap

theorem Tm.proof_map_id {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq (a.map (Sig.Hom.id S)) a := by
  induction a with
  | var x => have := Var.proof_map_id x; hmap
  | _ => hmap

theorem ETm.proof_map_id {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t : ETm S tid lck Γ L P) : HEq (t.map (Sig.Hom.id S)) t := by
  induction t with
  | app t v ih => have := Tm.proof_map_id v; hmap
  | let_ v r ih => have := Tm.proof_map_id v; hmap
  | op f v r ih => have := Tm.proof_map_id v; hmap
  | letpair v r ih => have := Tm.proof_map_id v; hmap
  | case v r₁ r₂ ih₁ ih₂ => have := Tm.proof_map_id v; hmap
  | abort v => have := Tm.proof_map_id v; hmap
  | join v r ih => have := Tm.proof_map_id v; hmap
  | detach v r ih => have := Tm.proof_map_id v; hmap
  | acquire v r ih => have := Tm.proof_map_id v; hmap
  | release v r ih => have := Tm.proof_map_id v; hmap
  | destroy v r ih => have := Tm.proof_map_id v; hmap
  | _ => hmap

theorem Var.proof_map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {Γ : Ctx S} {A : S.Ty}
    (x : Var Γ A) : HEq ((x.map h).map g) (x.map (h.comp g)) := by
  induction x <;> hmap

theorem Tm.proof_map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {ε : Eff} {Γ : Ctx S} {A : S.Ty}
    (a : Tm S ε Γ A) : HEq ((a.map h).map g) (a.map (h.comp g)) := by
  induction a with
  | var x => have := Var.proof_map_comp h g x; hmap
  | _ => hmap

theorem ETm.proof_map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {tid lck : S.Base} {Γ : Ctx S}
    {L : S.LTy} {P : S.CTy} (t : ETm S tid lck Γ L P) :
    HEq ((t.map h).map g) (t.map (h.comp g)) := by
  induction t with
  | app t v ih => have := Tm.proof_map_comp h g v; hmap
  | let_ v r ih => have := Tm.proof_map_comp h g v; hmap
  | op f v r ih => have := Tm.proof_map_comp h g v; hmap
  | letpair v r ih => have := Tm.proof_map_comp h g v; hmap
  | case v r₁ r₂ ih₁ ih₂ => have := Tm.proof_map_comp h g v; hmap
  | abort v => have := Tm.proof_map_comp h g v; hmap
  | join v r ih => have := Tm.proof_map_comp h g v; hmap
  | detach v r ih => have := Tm.proof_map_comp h g v; hmap
  | acquire v r ih => have := Tm.proof_map_comp h g v; hmap
  | release v r ih => have := Tm.proof_map_comp h g v; hmap
  | destroy v r ih => have := Tm.proof_map_comp h g v; hmap
  | _ => hmap

namespace ESig

variable {E E' E'' : ESig}

theorem proof_EAx_of_heq (E : ESig) {Γ Γ' : Ctx E.sig} {L L' : E.sig.LTy} {a b : E.Tm Γ L .reg}
    {a' b' : E.Tm Γ' L' .reg} (eΓ : Γ' = Γ) (eL : L' = L) (ha : HEq a' a) (hb : HEq b' b)
    (H : E.EAx a b) : E.EAx a' b' := by
  subst eΓ eL
  cases ha
  cases hb
  exact H

end ESig

end SSA
