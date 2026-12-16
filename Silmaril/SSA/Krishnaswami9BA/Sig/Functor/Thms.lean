module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Functor.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.Functor

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Functor.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

variable {S S' S'' : Sig}

/-! ## The identity -/

theorem Var.map_id {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) : HEq (x.map (Sig.Hom.id S)) x :=
  Var.proof_map_id x

/-- **The renaming of a value along the identity is the value.** -/
theorem Tm.map_id {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq (a.map (Sig.Hom.id S)) a :=
  Tm.proof_map_id a

/-- **The renaming of an erased term along the identity is the term.** -/
theorem ETm.map_id {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t : ETm S tid lck Γ L P) : HEq (t.map (Sig.Hom.id S)) t :=
  ETm.proof_map_id t

/-! ## Composition -/

theorem Var.map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {Γ : Ctx S} {A : S.Ty}
    (x : Var Γ A) : HEq ((x.map h).map g) (x.map (h.comp g)) :=
  Var.proof_map_comp h g x

/-- **The renaming of a value along a composite.** -/
theorem Tm.map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {ε : Eff} {Γ : Ctx S} {A : S.Ty}
    (a : Tm S ε Γ A) : HEq ((a.map h).map g) (a.map (h.comp g)) :=
  Tm.proof_map_comp h g a

/-- **The renaming of an erased term along a composite.** -/
theorem ETm.map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {tid lck : S.Base} {Γ : Ctx S}
    {L : S.LTy} {P : S.CTy} (t : ETm S tid lck Γ L P) :
    HEq ((t.map h).map g) (t.map (h.comp g)) :=
  ETm.proof_map_comp h g t

/-! ## Morphisms of erased signatures: identity and composition -/

namespace ESig

variable {E E' E'' : ESig}

/-- An axiom, at terms that are equal up to the proofs that their contexts and label types are
equal. -/
theorem EAx_of_heq (E : ESig) {Γ Γ' : Ctx E.sig} {L L' : E.sig.LTy} {a b : E.Tm Γ L .reg}
    {a' b' : E.Tm Γ' L' .reg} (eΓ : Γ' = Γ) (eL : L' = L) (ha : HEq a' a) (hb : HEq b' b)
    (H : E.EAx a b) : E.EAx a' b' :=
  proof_EAx_of_heq E eΓ eL ha hb H

/-- **The identity is a morphism of erased signatures.** -/
def Hom.id (E : ESig) : ESig.Hom E E where
  toHom := Sig.Hom.id E.sig
  flip_eq := rfl
  loc_eq := rfl
  tid_eq := rfl
  lck_eq := rfl
  ax := fun {Γ L e e'} H =>
    E.EAx_of_heq (Sig.Hom.ctx_id Γ) (LTy.map_id L) (ETm.map_id e) (ETm.map_id e') H

theorem Hom.comp_key (h : ESig.Hom E E') (g : ESig.Hom E' E'') {Γ : Ctx E.sig} {L : E.sig.LTy}
    {P : E.sig.CTy} (a : E.Tm Γ L P) :
    HEq (ETm.castNames ((congrArg g.base h.tid_eq).trans g.tid_eq)
        ((congrArg g.base h.lck_eq).trans g.lck_eq) (a.map (h.toHom.comp g.toHom)))
      (ETm.castNames g.tid_eq g.lck_eq
        ((ETm.castNames h.tid_eq h.lck_eq (a.map h.toHom)).map g.toHom)) :=
  (ETm.castNames_heq _ _ _).trans <| (ETm.map_comp h.toHom g.toHom a).symm.trans <|
    (ETm.map_castNames_heq g.toHom h.tid_eq h.lck_eq (a.map h.toHom)).symm.trans
      (ETm.castNames_heq g.tid_eq g.lck_eq _).symm

/-- **Two morphisms of erased signatures compose**, in diagram order. -/
def Hom.comp (h : ESig.Hom E E') (g : ESig.Hom E' E'') : ESig.Hom E E'' where
  toHom := h.toHom.comp g.toHom
  flip_eq := (congrArg g.eop h.flip_eq).trans g.flip_eq
  loc_eq := (congrArg g.base h.loc_eq).trans g.loc_eq
  tid_eq := (congrArg g.base h.tid_eq).trans g.tid_eq
  lck_eq := (congrArg g.base h.lck_eq).trans g.lck_eq
  ax := fun {Γ L e e'} H =>
    E''.EAx_of_heq (Sig.Hom.ctx_comp h.toHom g.toHom Γ).symm (LTy.map_map h.base g.base L).symm
      (Hom.comp_key h g e) (Hom.comp_key h g e') (g.ax (h.ax H))

/-- The renaming along the identity is the term. -/
theorem Hom.map_id {Γ : Ctx E.sig} {L : E.sig.LTy} {P : E.sig.CTy} (e : E.Tm Γ L P) :
    HEq ((Hom.id E).map e) e :=
  ETm.map_id e

/-- The renaming along a composite is the renaming along the second of the renaming along the
first. -/
theorem Hom.map_comp (h : ESig.Hom E E') (g : ESig.Hom E' E'') {Γ : Ctx E.sig} {L : E.sig.LTy}
    {P : E.sig.CTy} (e : E.Tm Γ L P) : HEq ((h.comp g).map e) (g.map (h.map e)) :=
  Hom.comp_key h g e

end ESig

end SSA
