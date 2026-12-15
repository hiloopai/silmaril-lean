module

public import Silmaril.SSA.Krishnaswami.Cat.LogPred.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Purity.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: pure terms denote pure maps (proofs.md §8.12)

A syntactically pure computation of EEC† between returner types, or between label types, denotes
a map with a pure Kleisli form, in every Elgot model:

* `Interp.validates_pure`: every Elgot model validates the side condition `Side.pure` of the two
  uniformity rules;
* `Interp.sound_cmp_pure`, `Interp.sound_val_pure`: so the theory of the notes, with iter-unif
  and fix-unif restricted to pure `h`, is sound in every Elgot model, with no proviso.

The proof is a logical-predicate argument (`SSA/Cat/LogPred.lean`).  Each computation type gets a
code in the model (`Interp.codeD`), hence a predicate of *value-like* elements `I → ⟦P⟧`, and the
denotation of a pure term preserves it (`Interp.pres_interpD`).  At a returner type the
value-like elements are the coevaluations of values (`Interp.good_ret`), which gives the
returner side.

The label side is the same argument in the dual model.  Each computation type gets a second
code, in the dual model (`Interp.codeL`), hence a predicate on the maps `⟦P⟧ → R`, and the
denotation of a pure term, read backwards, preserves it (`Interp.pres_interpL`).  No transport
along the self-translation of EEC† is needed: the dual model has the same objects and the same
maps.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace EEC

namespace Interp

open Model (Pres)

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-! ## The returner side -/

/-- The code of a computation type in the model.  Nothing is said about `R` and `⊤`. -/
def codeD : (P : CTy S.Base) → Model.Code M.toModel (I.ct P)
  | .ans => .triv _
  | .one => .one
  | .tensor A P => .tensor (I.vt A) (codeD P)
  | .arr A P => .arr (I.vt A) (codeD P)
  | .with_ P Q => .with_ (codeD P) (codeD Q)
  | .top => .triv _
  | .oplus P Q => .oplus (codeD P) (codeD Q)
  | .empty => .empty

/-- The code of a stoup in the model: the empty stoup is `I`. -/
def stpCodeD : (Δ : Stoup S) → Model.Code M.toModel (I.stp Δ)
  | none => .one
  | some P => I.codeD P

/-! ## The label side -/

/-- The code of a computation type in the dual model, where `R` is the unit, `A ⇒ P` is a
copower, `P & Q` is a coproduct and `⊤` is the initial object.  Nothing is said about `I` and
`∅`. -/
def codeL : (P : CTy S.Base) → Model.Code M.toModel.dual (I.ct P)
  | .ans => .one
  | .one => .triv _
  | .tensor A P => .arr (I.vt A) (codeL P)
  | .arr A P => .tensor (I.vt A) (codeL P)
  | .with_ P Q => .oplus (codeL P) (codeL Q)
  | .top => .empty
  | .oplus P Q => .with_ (codeL P) (codeL Q)
  | .empty => .triv _

/-- The code of a stoup in the dual model: nothing is said about the empty stoup. -/
def stpCodeL : (Δ : Stoup S) → Model.Code M.toModel.dual (I.stp Δ)
  | none => .triv _
  | some P => I.codeL P

end Interp

end EEC

end SSA
