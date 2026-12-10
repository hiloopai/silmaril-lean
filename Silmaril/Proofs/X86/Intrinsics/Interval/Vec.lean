module

public import Silmaril.X86.Intrinsics.Interval.Vec.Defs
public import Silmaril.X86.Intrinsics.Interval.Thms
public import Silmaril.Numeric.Vec.IEEE.Thms
public import Silmaril.X86.Datatype.Vec.Thms
import Silmaril.Proofs.X86.Intrinsics.Interval.Add

public section

namespace Silmaril.Proofs.X86.Intrinsics.IntervalAdd

open Silmaril.Numeric Silmaril.Numeric.Ieee754
open Silmaril.X86.Intrinsics Silmaril.X86.Intrinsics.IntervalAdd

variable {F : Std.Interchange} (p : Slots F) {l u v w : Binary F} {ab cd : ℚ × ℚ}

private theorem endpoints_finite (hi : Interval.finiteBounds? l u = some ab) (k : p.fp.Index) :
    ∃ s m, (endpoints p l u k).datum = .fin s m := by
  unfold Interval.finiteBounds? at hi
  split at hi <;> try contradiction
  rename_i s m t n hl hu
  unfold endpoints
  split
  · exact ⟨!s, m, by rw [Interval.datum_neg, hl]; rfl⟩
  · exact ⟨t, n, hu⟩

theorem arith_eq_upward (hi : Interval.finiteBounds? l u = some ab)
    (hj : Interval.finiteBounds? v w = some cd) :
    let r := upward p l u v w
    p.fp.arith .add (.supplied .towardPositive) (encode p l u) (encode p v w) =
      ⟨p.fp.lanes.packVec Binary.bits (Vec.IEEE.values r), Vec.IEEE.flags r⟩ := by
  have lane (k : p.fp.Index) :
      FP.Op.add.eval .towardPositive (p.fp.read (encode p l u) k) (p.fp.read (encode p v w) k) =
        upward p l u v w k := by
    obtain ⟨_, _, hx⟩ := endpoints_finite p hi k
    obtain ⟨_, _, hy⟩ := endpoints_finite p hj k
    simp only [encode, FP.read_pack, upward, devectorize]
    exact eval_add hx hy
  dsimp only
  let out := p.fp.arith .add (.supplied .towardPositive) (encode p l u) (encode p v w)
  change Output.mk out.value out.flags = _
  congr 1
  · apply p.fp.lanes.ext
    intro k
    simp only [devectorize]
    change (p.fp.read out.value k).bits = _
    simp only [out, FP.read_arith, lane]
  · funext k
    simp only [out, FP.flags_arith, lane, devectorize]

end Silmaril.Proofs.X86.Intrinsics.IntervalAdd
