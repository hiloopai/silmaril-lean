module

public import Silmaril.Logic.Lem.Recursion.Ranked.Equations
public import Silmaril.Logic.Lem.Recursion.Source.Targets.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Ranked.Source

/-! # Source equations and institutional coverage for ranked declarations -/

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Origin
open Core
variable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
  (o : Origin w s b) (r : o.Ranks)

/-- Formation of the *original* conditional, including the bound
recursive name, under the installed world's active expression rules. -/
theorem forms (on : w.rules.isSome) : o.Forms r := Proofs.forms o r on

/-- With the standard conditional, the lowered right-hand side also
computes the original equation after changing the imports. -/
theorem defines {I : TypeModel} (N : Model (w.frag.sum o.signature.fragment))
    (std : N.reduct (w.data.comp Hom.left) = Data.model)
    (eq : o.arms.Equations N) (δ : TyEnv 0) (x : Val δ o.input) (y : Val δ o.acc) :
    N _ (.inr (.fn 0)) δ x y = o.rhs.eval N δ (((emptyEnv δ).push x).push y) :=
  (eq δ x y).trans (Proofs.rhs o N std δ x y).symm

/-- A sufficient coverage condition for one old model. The order
and carrier representation can differ from the designated runtime. -/
theorem expansion (C : Development.Contract w.frag) (M : Interpretation w.frag)
    (old : M ∈ C.admitted) (rank : letI := M.types; ∀ δ, o.arms.Rank M.terms δ) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (Development.solutions o.arms.group))).admitted,
      N.reduct Hom.left = M :=
  Development.recursive_expansion _ C M old (o.arms.total M.terms rank)

/-- Follow a relational installation through any subsequent checked
history. This does not assert coverage or uniqueness without a rank
on the changed imports. -/
theorem portable (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (o.world r) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (Development.solutions o.arms.group))))).Model) :
    v.lookup (s.key (Source.name b)) = some (o.entry.map tail.hom) ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      o.arms.Equations N ∧ Source.GroupTargets o.arms.group N :=
  Proofs.portable o r P C tail A

end Silmaril.Logic.Lem.Recursion.Ranked.Origin
