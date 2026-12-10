module

public import Silmaril.X86.Intrinsics.Products.Defs
public import Silmaril.X86.Intrinsics.Permute.Thms

public section

namespace Silmaril.X86.Intrinsics.Words

open Datatype Numeric

variable {bits : Nat} {u v : WordSize} (p : Words bits u) (q : Words bits v)
  (sx sy : Signedness) (acc x y old : BitVec bits) (m : Mask) (i : q.Index)

theorem dot_active (sat : Bool) (h : m.active i.val = true) :
    q.lanes.get (p.dot q sx sy sat acc x y m old) i =
      let count := v.bits / u.bits
      let n := (q.read .signed acc i).toInt + p.products sx sy x y (i.val * count) count
      if sat then clamp v .signed n else BitVec.ofInt _ n := by
  simp only [dot, get_write, h, ↓reduceIte]

theorem dot_inactive (sat : Bool) (h : m.active i.val = false) :
    q.lanes.get (p.dot q sx sy sat acc x y m old) i = m.fallback (q.lanes.get old i) := by
  simp [dot, h]

theorem products_two (start : Nat) :
    p.products sx sy x y start 2 =
      number u sx (p.pick x start) * number u sy (p.pick y start) +
      number u sx (p.pick x (start + 1)) * number u sy (p.pick y (start + 1)) := by
  simp [products, List.range_succ]

theorem sadSum_self (b : Words bits .byte) (start count : Nat) :
    b.sadSum x x start start count = 0 := by
  simp [sadSum]

theorem get_sad (w : Width) (x y : BitVec w.bits) (i : (ofWidth w .qword).Index) :
    (ofWidth w .qword).lanes.get (sad w x y) i =
      .ofNat _ ((ofWidth w .byte).sadSum x y (8 * i.val) (8 * i.val) 8) :=
  (ofWidth w .qword).lanes.get_pack _ i

end Silmaril.X86.Intrinsics.Words
