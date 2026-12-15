module

public import Silmaril.SSA.Krishnaswami.Model.KleisliFragments.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/KleisliFragments.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace KleisliModel

open EEC

variable (T : StrongElgotMonad (Type u)) {S : Sig} (I : EEC.Interp S (elgotModel T))

section same

variable (base : S.Base → Type u)
  (pop : ∀ p : S.POp, vty (model T.toMonad) base (ofTy (S.psrc p)) ⟶
    vty (model T.toMonad) base (ofTy (S.ptrg p)))
  (eop : ∀ f : S.EOp, vty (model T.toMonad) base (ofTy (S.esrc f)) ⟶
    T.obj (vty (model T.toMonad) base (ofTy (S.etrg f))))

theorem proof_directInterp_interp_eop (f : S.EOp) :
    HEq ((directInterp T (interp T S base pop eop)).eop f) (eop f) :=
  ((kdEquivElgot T).fwd_heq ((interp T S base pop eop).vt_toD _).symm
    ((interp T S base pop eop).vt_toD _).symm
    ((interp T S base pop eop).toD_eop_heq f).symm).trans
    (heq_of_eq (interp_eopD T S base pop eop f))

theorem proof_labelInterp_interp_eop (f : S.EOp) :
    HEq ((labelInterp T (interp T S base pop eop)).eop f) (eop f) :=
  ((klEquivElgot T).fwd_heq ((interp T S base pop eop).vt_toL _).symm
    ((interp T S base pop eop).vt_toL _).symm
    ((interp T S base pop eop).toL_eop_heq f).symm).trans
    (heq_of_eq (interp_eopL T S base pop eop f))

end same

end KleisliModel

end SSA
