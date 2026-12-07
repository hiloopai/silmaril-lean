module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine

open TypedBranch TypedBranch.Skeleton
open ReturnJoin
open GuardBinding.Semantics.Decision (wireName minName maxName)

/-- Compose the certified receiver with the existing installed return slice.
Both sides use term references in `slice.ast`. The caller still has to link
that slice to the installed reader and establish its assertion truth and
specified read; no return-value agreement is a premise. -/
theorem Link.receiver_eq_return {n : Nat} {m : Maps Nat n} {s : Spine} {e : Fin n ≃ Fin n} {i : Fin n}
    (l : Link m s e i) (v : ReturnJoin.Valuation) (slice : Slice) (c : ReturnJoin.Core slice) (z : Int)
    (scalar : l.scalar = slice.primitive)
    (satisfied : ∀ q ∈ m.binds, eval v slice q.1 = eval v slice q.2)
    (read : ExactRf.Semantics.primitive v.rf 1 = .specified z)
    (lo : v.rf.guard.int (wireName minName) ≤ z) (hi : z ≤ v.rf.guard.int (wireName maxName))
    (load : eval v slice c.load.installed = some (.bool true))
    (unpack : eval v slice c.destruct.installed = some (.bool true))
    (ret : eval v slice c.binding.installed = some (.bool true)) :
    (m.operand s.argumentId).bind (eval v slice) = eval v slice slice.original := by
  rw [l.receiver_value _ satisfied, scalar]
  exact (original_eq_primitive v slice c z read lo hi load unpack ret).symm

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine
