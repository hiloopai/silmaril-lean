module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Consistent.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Consistency of the theory of λ_iter

For a signature with no pure instructions, the relational model interprets every term, and it
separates `ιl ()` from `ιr ()`.  By soundness these two terms are not provably equal, so the
equational theory is consistent.

(With pure instructions the theory can be inconsistent: an instruction `p : 1 → 0` makes every
two terms equal.)
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

variable (S : Sig) [IsEmpty S.POp]

/-- An interpretation in the relational model: every base type is a point and every effectful
instruction diverges. -/
def trivInterp : Interp S (rel.{0}) where
  base _ := PUnit
  pop p := isEmptyElim p
  eop _ := fun _ => ∅

end TypeModel

end SSA
