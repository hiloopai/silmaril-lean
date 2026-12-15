module

public import Silmaril.SSA.Krishnaswami.Model.KleisliFragments.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.KleisliFragments

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/KleisliFragments.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace KleisliModel

open EEC

variable (T : StrongElgotMonad (Type u)) {S : Sig} (I : EEC.Interp S (elgotModel T))

/-! ### The case `⟦f⟧_d = ⟦f⟧_l = ⟦f⟧` -/

section same

variable (base : S.Base → Type u)
  (pop : ∀ p : S.POp, vty (model T.toMonad) base (ofTy (S.psrc p)) ⟶
    vty (model T.toMonad) base (ofTy (S.ptrg p)))
  (eop : ∀ f : S.EOp, vty (model T.toMonad) base (ofTy (S.esrc f)) ⟶
    T.obj (vty (model T.toMonad) base (ofTy (S.etrg f))))

/-- For the interpretation `interp T S base pop eop` in `𝓜_T`, the corresponding interpretation
of λ_iter in the indexed Elgot Freyd category of `T` interprets each effectful instruction `f` by
the given
Kleisli map `eop f`.  (Heterogeneous: the two source and target objects are the denotations of
the same types in the two semantics.) -/
theorem directInterp_interp_eop (f : S.EOp) :
    HEq ((directInterp T (interp T S base pop eop)).eop f) (eop f) :=
  proof_directInterp_interp_eop T base pop eop f

/-- For the interpretation `interp T S base pop eop` in `𝓜_T`, the corresponding interpretation
of λ_lab in the indexed Elgot Freyd category of `T` interprets each effectful instruction `f` by
the same
Kleisli map `eop f`. -/
theorem labelInterp_interp_eop (f : S.EOp) :
    HEq ((labelInterp T (interp T S base pop eop)).eop f) (eop f) :=
  proof_labelInterp_interp_eop T base pop eop f

end same

end KleisliModel

end SSA
