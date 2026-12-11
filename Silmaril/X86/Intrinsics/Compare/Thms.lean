module

public import Silmaril.X86.Intrinsics.Compare.Defs
public import Silmaril.X86.Intrinsics.FP.Thms
import Silmaril.Numeric.Ieee754.Thms

public section

namespace Silmaril.X86.Intrinsics

open Numeric.Ieee754

@[simp] theorem maskBits_get {n} (f : Fin n → Bool) (i : Fin n) :
    (maskBits f).getLsbD i.val = f i := by
  rw [maskBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, i.isLt]

namespace FP

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F)

theorem extremum_second (isMax : Bool) (x y : Binary F)
    (h : x.datum.compareValue y.datum = none ∨ x.datum.compareValue y.datum = some .eq) :
    (extremum isMax x y).value = y := by
  rcases h with h | h <;> unfold Binary.datum at h <;>
    simp [extremum, ofOutcome, Std.minMax, Std.Interchange.encoding, h]

theorem read_cmp (legacy : Bool) (imm : BitVec 8) (x y : BitVec bits) (i : p.Index) :
    (p.read (p.cmp legacy imm x y).value i).bits =
      if (test (if legacy then imm &&& 7 else imm) (p.read x i) (p.read y i)).value
      then -1 else 0 := by
  simp only [cmp, read_run]; rfl

variable (form : Form bits) (m : Mask) (sae : Bool) (f : p.Index → Result Bool) (i : p.Index)

@[simp] theorem writeK_bit :
    (p.writeK form m sae f).value.getLsbD i.val = (p.testK form m sae f i).value :=
  maskBits_get _ i

theorem writeK_inactive (h : form.copies i.val = true ∨ m.active i.val = false) :
    (p.writeK form m sae f).value.getLsbD i.val = false ∧
      (p.writeK form m sae f).flags i = Flags.empty := by
  rw [writeK_bit]
  rcases h with h | h <;> simp [writeK, testK, h, Result.pure]

theorem writeK_active (h : form.copies i.val = false) (a : m.active i.val = true) :
    (p.writeK form m sae f).value.getLsbD i.val = (f i).value ∧
      (p.writeK form m sae f).flags i = if sae then Flags.empty else (f i).flags := by
  rw [writeK_bit]
  cases sae <;> simp [writeK, testK, h, a, Result.pure]

end FP
end Silmaril.X86.Intrinsics
