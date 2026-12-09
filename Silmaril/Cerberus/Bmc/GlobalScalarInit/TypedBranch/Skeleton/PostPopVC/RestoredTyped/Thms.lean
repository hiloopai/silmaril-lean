module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped

open GuardBinding.Semantics

/-- A typed interpretation respecting the two finite PNVI reads gives exactly
 the VC 1 bit in the restored model table. No other pointer values are assumed. -/
theorem pointer_bit {r : Receipt} (l : Linked r) (v : Nat → Body1.Pointer Int)
    (a : Nat → Int) (off : Body1.Pointer Int → Int)
    (lv : v r.body1.lhs = .allocated r.typed.pointer.leftProv r.typed.pointer.leftIndex)
    (av : a r.body1.address = r.typed.pointer.rightIndex) :
    l.table[r.body1.vcRoot]? = some (some (Body1.positive r.body1 v off)) := by
  rw [Body1.positive_of_binding r.capture r.body1 v a off l.check1
    (by simpa only [Body1.binding, l.prov, l.index, av] using lv)]
  exact l.bit1

/-- VC 3 matches the same table without assuming a literal value; the checked
loaded read is provenance, not a premise for this constructor coverage test. -/
theorem loaded_bit {r : Receipt} (l : Linked r) (v : Nat → Loaded) :
    l.table[r.body3.vcRoot]? = some (some (Body3.positive r.body3 v)) := by
  rw [Body3.positive_of_check r.capture r.body3 v l.check3]
  exact l.bit3

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped
