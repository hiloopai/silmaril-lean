module

public import Silmaril.X86.Intrinsics.Short.Defs
public import Silmaril.X86.Intrinsics.Convert.Thms

public section

namespace Silmaril.X86.Intrinsics.Short

open Numeric.Ieee754

variable (w : Width) (d x y : BitVec w.bits) (m : Mask)

theorem get_narrowTwo (i : (Words.ofWidth w .word).Index) :
    (Words.ofWidth w .word).lanes.get (narrowTwo w x y d) i =
      (toBF ⟨(Words.ofWidth w .dword).pick (if i.val < w.bits / 32 then y else x)
        (i.val % (w.bits / 32))⟩).bits :=
  (Words.ofWidth w .word).lanes.get_pack _ i

theorem dotBF_flags (i : (FP.ps w).Index) :
    (dotBF w d x y m).flags i = Flags.empty := by
  cases h : m.active i.val <;> simp [dotBF, FP.lane, Form.copies, h, Result.pure]

theorem complex_active (acc conj : Bool) (rc : RoundingMode) (i : (Words.ofWidth w .dword).Index)
    (h : m.active i.val = true) :
    let p := (Words.ofWidth w .dword).lanes
    let r := complex w acc conj (.supplied rc) d x y .packed m
    let s := complexPair acc conj rc (p.get d i) (p.get x i) (p.get y i)
    p.get r.value i = s.value ∧ r.flags i = s.flags :=
  Convert.active _ _ .packed x d m false _ i i.isLt rfl h

theorem complex_inactive (acc conj : Bool) (rc : Rounding) (i : (Words.ofWidth w .dword).Index)
    (h : m.active i.val = false) :
    let p := (Words.ofWidth w .dword).lanes
    let r := complex w acc conj rc d x y .packed m
    p.get r.value i = m.fallback (p.get d i) ∧ r.flags i = Flags.empty :=
  Convert.inactive _ _ .packed x d m rc.sae _ i i.isLt rfl h

end Silmaril.X86.Intrinsics.Short
