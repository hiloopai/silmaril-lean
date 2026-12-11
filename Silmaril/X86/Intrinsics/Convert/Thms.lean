module

public import Silmaril.X86.Intrinsics.Convert.Defs
public import Silmaril.X86.Intrinsics.Permute.Thms

public section

namespace Silmaril.X86.Intrinsics.Convert

open Datatype Numeric Numeric.Ieee754

variable {src dst a b : Nat} (p : Packed src a) (q : Packed dst b)
  (form : Form dst) (upper old : BitVec dst) (m : Mask) (sae : Bool)
  (f : p.Index → Result (BitVec b)) (i : q.Index)

@[simp] theorem get_run :
    q.get (run p q form upper old m sae f).value i =
      (lane p q form upper old m sae f i).value :=
  q.get_pack _ i

@[simp] theorem flags_run :
    (run p q form upper old m sae f).flags i = (lane p q form upper old m sae f i).flags := rfl

theorem packed_tail (h : src / a ≤ i.val) :
    q.get (run p q .packed upper old m sae f).value i = 0 ∧
      (run p q .packed upper old m sae f).flags i = Flags.empty := by
  simp [lane, Form.copies, Nat.not_lt.mpr h, Result.pure]

theorem inactive (h : i.val < src / a) (c : form.copies i.val = false)
    (hm : m.active i.val = false) :
    q.get (run p q form upper old m sae f).value i = m.fallback (q.get old i) ∧
      (run p q form upper old m sae f).flags i = Flags.empty := by
  simp [lane, h, c, hm, Result.pure]

theorem active (h : i.val < src / a) (c : form.copies i.val = false)
    (hm : m.active i.val = true) :
    q.get (run p q form upper old m sae f).value i = (f ⟨i.val, h⟩).value ∧
      (run p q form upper old m sae f).flags i =
        if sae then Flags.empty else (f ⟨i.val, h⟩).flags := by
  cases sae <;> simp [lane, h, c, hm, Result.pure]

theorem get_packSat {u v : WordSize} (p : Words src u) (q : Words src v)
    (sg : Signedness) (x y : BitVec src) (i : q.Index) :
    q.lanes.get (packSat p q sg x y) i =
      let half := 128 / u.bits
      Words.clamp v sg (p.pick (if i.val / half % 2 == 0 then x else y)
        (i.val / (2 * half) * half + i.val % half)).toInt :=
  q.lanes.get_pack _ i

end Silmaril.X86.Intrinsics.Convert
