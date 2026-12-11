module

public import Silmaril.X86.Intrinsics.Strings.Defs
public import Silmaril.X86.Intrinsics.Permute.Thms

public section

namespace Silmaril.X86.Intrinsics.Strings

variable {s : Datatype.WordSize} (p : Words 128 s) (imm : BitVec 8)
  (x y : BitVec 128) (nx ny : Nat) (i : p.Index)

theorem length_neg (k : Int) : length p x (some (-k)) = length p x (some k) := by
  simp [length]

theorem bit :
    (resultBits p imm x y nx ny).getLsbD i.val =
      polarity imm (decide (i.val < ny)) (aggregate p imm x y nx ny i.val) :=
  maskBits_get _ i

theorem invalid_masked (h : ny ≤ i.val) (masked : imm.getLsbD 5 = true) :
    (resultBits p imm x y nx ny).getLsbD i.val = aggregate p imm x y nx ny i.val := by
  rw [bit]; simp only [polarity, masked, Nat.not_lt.mpr h]; simp

/-- Equal-each keeps two invalid positions equal. Masked negation cannot flip them. -/
theorem both_invalid (hx : nx ≤ i.val) (hy : ny ≤ i.val)
    (each : imm.toNat / 4 % 4 = 2) (masked : imm.getLsbD 5 = true) :
    (resultBits p imm x y nx ny).getLsbD i.val = true := by
  rw [invalid_masked p imm x y nx ny i hy masked]
  simp [aggregate, each, Nat.not_lt.mpr hx, hy]

end Silmaril.X86.Intrinsics.Strings
