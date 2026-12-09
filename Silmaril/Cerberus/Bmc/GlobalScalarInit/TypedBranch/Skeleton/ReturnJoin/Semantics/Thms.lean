module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Correctness

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin

open GuardBinding.Semantics.Decision (wireName minName maxName)
open ExactRf.Semantics (primitive)

/-- For the checked installed load, destructor and return equations, a
specified in-range row-5 read forces the original return expression. Neither
an extracted constant nor an SMT solver status is a premise. -/
theorem original_eq_primitive (v : Valuation) (s : Slice) (c : Core s) (z : Int)
    (p : primitive v.rf 1 = .specified z)
    (lo : v.rf.guard.int (wireName minName) ≤ z) (hi : z ≤ v.rf.guard.int (wireName maxName))
    (load : eval v s c.load.installed = some (.bool true))
    (unpack : eval v s c.destruct.installed = some (.bool true))
    (bind : eval v s c.binding.installed = some (.bool true)) :
    eval v s s.original = eval v s s.primitive :=
  original_eq v s c z p lo hi load unpack bind

/-- Compose with exact CAT selection in the very same valuation. -/
theorem original_of_selected (v : Valuation) (s : Slice) (c : Core s) (h : CatSource.Semantics.Selected v)
    (lo : v.rf.guard.int (wireName minName) ≤ 23) (hi : 23 ≤ v.rf.guard.int (wireName maxName))
    (load : eval v s c.load.installed = some (.bool true))
    (unpack : eval v s c.destruct.installed = some (.bool true))
    (bind : eval v s c.binding.installed = some (.bool true)) :
    eval v s s.original = some (.loadedInt (.specified 23)) :=
  original_selected v s c h lo hi load unpack bind

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin
