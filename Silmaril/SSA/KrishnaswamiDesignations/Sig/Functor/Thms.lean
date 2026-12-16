module

public import Silmaril.SSA.Krishnaswami599.Sig.Functor.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.LTmMap.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Transport.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.Functor

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Functor.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SSA.Designated

open _root_.SSA.Ref

variable {S S' S'' : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Γ' : Ctx S} {L L' : S.LTy} {P P' : S.CTy} {A A' : S.Ty}

@[simp]
theorem castHead_heq_left {𝒩' : S.ThrDes} (e : A = A') (t : ETm 𝒩 (A :: Γ) L P)
    (u : ETm 𝒩' Γ' L' P') : HEq (castHead e t) u ↔ HEq t u :=
  proof_castHead_heq_left e t u

@[simp]
theorem castHead_heq_right {𝒩' : S.ThrDes} (e : A = A') (t : ETm 𝒩 (A :: Γ) L P)
    (u : ETm 𝒩' Γ' L' P') : HEq u (castHead e t) ↔ HEq u t :=
  proof_castHead_heq_right e t u

theorem castNames_heq {𝒩' : S.ThrDes} (ht : 𝒩.tid = 𝒩'.tid) (hl : 𝒩.lck = 𝒩'.lck)
    (t : ETm 𝒩 Γ L P) : HEq (castNames ht hl t) t := by
  obtain rfl := Sig.ThrDes.ext ht hl
  rfl

theorem map_castHead (g : Sig.Hom S S') (e : A = A') (t : ETm 𝒩 (A :: Γ) L P) :
    (castHead e t).map g = castHead (congrArg g.ty e) (t.map g) :=
  proof_map_castHead g e t

theorem map_castNames_heq (g : Sig.Hom S S') {𝒩' : S.ThrDes} (ht : 𝒩.tid = 𝒩'.tid)
    (hl : 𝒩.lck = 𝒩'.lck) (t : ETm 𝒩 Γ L P) : HEq ((castNames ht hl t).map g) (t.map g) := by
  obtain rfl := Sig.ThrDes.ext ht hl
  rfl

end ETm

/-- **The renaming of an erased term along the identity is the term.** -/
theorem ETm.map_id {𝒩 : S.ThrDes} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t : ETm 𝒩 Γ L P) : HEq (t.map (Sig.Hom.id S)) t :=
  ETm.proof_map_id t

/-- **The renaming of an erased term along a composite.** -/
theorem ETm.map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {𝒩 : S.ThrDes} {Γ : Ctx S}
    {L : S.LTy} {P : S.CTy} (t : ETm 𝒩 Γ L P) :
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

end SSA.Designated
