module

public import Silmaril.X86.Intrinsics.Variants.Defs
public import Silmaril.X86.Intrinsics.Products.Thms

public section

namespace Silmaril.X86.Intrinsics

open Numeric.Ieee754

theorem Words.get_unsignedDot {bits s} (p : Words bits s) (q : Words bits .dword)
    (sat : Bool) (acc x y : BitVec bits) (i : q.Index) :
    q.lanes.get (p.unsignedDot q sat acc x y) i =
      let count := 32 / s.bits
      let n := (q.read .unsigned acc i).toInt +
        p.products .unsigned .unsigned x y (i.val * count) count
      if sat then Words.clamp .dword .unsigned n else BitVec.ofInt _ n :=
  q.lanes.get_pack _ i

theorem MM.piToSingle_upper (rc : RoundingMode) (old : BitVec 128) (x : BitVec 64) :
    (piToSingle rc old x).value.extractLsb' 64 64 = old.extractLsb' 64 64 := by
  exact BitVec.extractLsb'_append_eq_left

theorem MM.get_shuffleBytes (x ctrl : BitVec 64) (i : (words .byte).Index) :
    (words .byte).lanes.get (shuffleBytes x ctrl) i =
      let c := (words .byte).lanes.get ctrl i
      if c.msb then 0 else (words .byte).pick x (c.toNat % 8) :=
  (words .byte).lanes.get_pack _ i

end Silmaril.X86.Intrinsics
