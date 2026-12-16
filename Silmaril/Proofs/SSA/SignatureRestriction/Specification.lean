module

public import Silmaril.SSA.SignatureRestriction.Specification.Defs

/-! The strict X2 specification on a source ghost sort. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

local notation "I₀" => reduct h I hf hl
local notation "hom" => h.actHom (𝔸 := 𝔸) I.base

variable {k : s.EOp}

private theorem sort_elem (A : s.Ty) {D : t.Ty} (e : h.ty A = D)
    (a : TyDen (rebase h.base I.base) A) :
    elem (sortEq h I A e) a = cast (congrArg (TyDen I.base) e) (TyDen.toMap h.base I.base A a) := by
  subst D
  exact tyElem h I.base A a

theorem arg_eq (k : s.EOp) (a : TyDen (rebase h.base I.base) (s.esrc k)) :
    (hom).arg k a = elem (sortEq h I (s.esrc k) (h.esrc k).symm) a := by
  exact (sort_elem h I _ (h.esrc k).symm a).symm

theorem reply_eq (k : s.EOp) (x : I.ty (t.etrg (h.eop k))) :
    elem (sortEq h I (s.etrg k) (h.etrg k).symm) ((hom).ret k x) = x := by
  erw [sort_elem h I _ (h.etrg k).symm]
  simp only [Sig.Hom.actHom, TyDen.toMap_ofMap, cast_cast, cast_eq]

theorem specification_contract (U : Spec I.toInterpretation (h.eop k)) (G : s.Ty) (e : h.ty G = U.G) :
    Contract h I hf hl (specification h I hf hl U G e) U := by
  intro a b w hw
  refine ⟨elem (sortEq h I G e) b, hw, ?_, ?_⟩
  · erw [arg_eq h I, supp_elem, supp_elem]
    rfl
  · intro x
    change _ ⊆ U.post _ _ (elem (sortEq h I _ (h.etrg k).symm) ((hom).ret k x))
    erw [reply_eq h I]

theorem specification_valid (U : Spec I.toInterpretation (h.eop k)) (G : s.Ty) (e : h.ty G = U.G)
    {fr : Prop} (hv : U.Valid fr) :
    (specification h I hf hl U G e).Valid fr := by
  exact spec_valid h I hf hl (specification_contract h I hf hl U G e) id hv

end SSA.SignatureRestriction.Proofs
