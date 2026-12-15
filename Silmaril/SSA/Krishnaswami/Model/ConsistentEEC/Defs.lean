module

public import Silmaril.SSA.Krishnaswami.Model.RelEEC.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/ConsistentEEC.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Consistency of EEC† without the uniformity rules

For a signature with no pure instructions, the Elgot model of relations interprets every term,
and it separates `F (ιl ())` from `F (ιr ())`.  By soundness these are not provably equal in the
theory without iter-unif and fix-unif.

For the full theory the same argument needs every syntactically pure `h` to be pure in the
model.  That is proofs.md §8.12 (`EEC.Interp.validates_pure`), proved after this file; the
statement here has not been extended to the full theory.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

open EEC

variable (S : Sig) [IsEmpty S.POp]

/-- An interpretation in the Elgot model of relations: every base type is a point and every
effectful instruction is the empty relation. -/
def relInterp : EEC.Interp S (relElgot.{0}) where
  base _ := PUnit
  pop p := isEmptyElim p
  eopD _ := ↾fun _ _ _ => False
  eopL _ := ↾fun _ _ _ => False

end TypeModel

end SSA
