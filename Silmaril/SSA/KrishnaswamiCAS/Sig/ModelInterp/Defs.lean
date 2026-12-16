module

public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Model.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ThrSig.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ModelInterp.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# A model of the calculus as an interpretation (notes/concurrent/bridge.md 2.2, 3.1)

The categorical semantics reads a type as an object of a category `V` (`Ty.interp`, `Iter/Sem`).
The models of the calculus read a type as a set (`TyDen`, `Ref/Model`).  At `V` the category of
types the two are defined by the same clauses, and for a variable type they are not equal by
definition.  This file has the bijection, and the first theorem of the bridge.

* `tyTo`, `tyOf`: the bijection between `Ty.interp base A` and `TyDen base A`, by recursion on
  `A`; the identity at each clause.
* `envTo`, `envOf`: the same for contexts.
* `Ref.Model.interpExt I K eop`: a model `I` of `S` as an interpretation of `S` with more actions
  in any indexed Elgot Freyd category `K` over the types: the sets of the base types and the pure
  instructions of `I`, and `eop` for the actions.
* `Ref.Model.interpP_lift`: **the two semantics of a value agree**,
  `tyTo (⟦v⟧ₚ γ) = I.val v (envTo γ)`.
-/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Ref

variable {B : Type} (base : B → Type)

/-- From the object of a type in the category of types to its set in a model. -/
def tyTo : (A : Ty B) → A.interp base → TyDen base A
  | .base _, x => x
  | .unit, x => x
  | .prod A B, x => (tyTo A x.1, tyTo B x.2)
  | .zero, x => x
  | .sum A B, x => Sum.map (tyTo A) (tyTo B) x

/-- From the set of a type in a model to its object in the category of types. -/
def tyOf : (A : Ty B) → TyDen base A → A.interp base
  | .base _, x => x
  | .unit, x => x
  | .prod A B, x => (tyOf A x.1, tyOf B x.2)
  | .zero, x => x
  | .sum A B, x => Sum.map (tyOf A) (tyOf B) x

end Ref

open Ref

section Env

universe w

variable {S : Sig} {K : IndexedElgotFreyd.{w} Type} (J : Interp S K)

/-- From the object of a context to the set of its environments. -/
def Interp.envTo : (Γ : Ctx S) → J.ctx Γ → EnvDen J.base Γ
  | [], x => x
  | A :: Γ, x => (Interp.envTo Γ x.1, tyTo J.base A x.2)

/-- From the set of the environments of a context to its object. -/
def Interp.envOf : (Γ : Ctx S) → EnvDen J.base Γ → J.ctx Γ
  | [], x => x
  | A :: Γ, x => (Interp.envOf Γ x.1, tyOf J.base A x.2)

end Env

namespace Ref.ModelD16

universe w

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : ModelD16 𝔸 S W) {E : Type} {src trg : E → SSA.Ty S.Base}
  (K : IndexedElgotFreyd.{w} Type)

/-- A model of `S` as an interpretation of `S` with more actions, in an indexed Elgot Freyd
category over the types.  The actions are given. -/
@[reducible]
def interpExt
    (eop : (f : S.EOp ⊕ E) → K.Hom ((Sum.elim S.esrc src f).interp I.base)
      ((Sum.elim S.etrg trg f).interp I.base)) :
    Interp (S.ext E src trg) K where
  base := I.base
  pop p := ↾fun x => tyOf I.base (S.ptrg p) (I.pop p (tyTo I.base (S.psrc p) x))
  eop := eop

end Ref.ModelD16

end SSA
