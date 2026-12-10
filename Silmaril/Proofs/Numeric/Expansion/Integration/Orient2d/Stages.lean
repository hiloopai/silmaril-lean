module

public import Silmaril.Numeric.Expansion.Integration.Orient2d.Defs
import Silmaril.Numeric.Expansion.Thms
import Mathlib.Tactic.Ring

/-! Conservation, nonoverlap, storage bounds and the paths through the refinement. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Orient2d

open Silmaril.Numeric.Ieee754 hiding Result
open Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Orient2d

variable {F : Std.Interchange} {α : Type} {k : Backend F α} {d : Differences α}
variable {o : Ops α} {b : Bands α} {xs ys : List α} {ts : Terms α} {r : Result α}

theorem accumulate_spec (s : SumExact o) (m : ProductExact o) (sep : SumSeparated o b)
    (hn : Normal o b xs) (h : accumulate? o xs ts = some ys) :
    Normal o b ys ∧ ys.length ≤ xs.length + 2 * ts.length ∧
      value o ys = value o xs + total o ts := by
  induction ts generalizing xs with
  | nil => cases h; simp [hn, total]
  | cons t ts ih =>
    obtain ⟨x, y⟩ := t
    rw [accumulate?] at h
    split at h
    · rename_i hz
      obtain ⟨hn', hl, hv⟩ := ih hn h
      refine ⟨hn', by simp only [List.length_cons]; omega, ?_⟩
      rw [total, mul_eq_zero.mpr hz, zero_add, hv]
    · obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨zs, hs, hr⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨hn', hl, hv⟩ := ih (sum_normal sep hn hs) hr
      refine ⟨hn', ?_, ?_⟩
      · have he : (emit o p.lo (emit o p.hi [])).length ≤ 2 := by
          unfold emit
          split_ifs <;> simp
        have := sum_length hs
        simp only [List.length_cons]
        omega
      · rw [hv, sum_value s hs, emit_value, emit_value, value, total, ← m _ _ _ hp]
        ring

private theorem total_append (o : Ops α) (ts us : Terms α) :
    total o (ts ++ us) = total o ts + total o us := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih => cases t; simp [total, ih, add_assoc]

theorem stages_iff : stages? k d = some r ↔ Reached k d r := by
  unfold stages? Reached
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [Option.bind_eq_some_iff]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  by_cases hh : Safe k h (remaining k d .heads)
  · simp [hh, eq_comm]
  simp only [hh, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or,
    Option.bind_eq_some_iff]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  by_cases hl : Safe k l (remaining k d .linear)
  · simp [hl, eq_comm]
  cases r
  cases accumulate? k.ops l (tails k d) <;> simp [hl, eq_comm, and_comm]

theorem stages_spec (hk : Laws k) (h : stages? k d = some r) :
    Normal k.ops k.bands r.words ∧ r.words.length ≤ r.stage.limit ∧
    Safe k r.words (remaining k d r.stage) ∧
    value k.ops r.words + total k.ops (remaining k d r.stage) =
      total k.ops (heads k d) + total k.ops (cross k d) + total k.ops (tails k d) := by
  obtain ⟨xs, hx, hr⟩ := stages_iff.mp h
  obtain ⟨nx, lx, vx⟩ := accumulate_spec hk.sum hk.product hk.separated (normal_nil ..) hx
  change xs.length ≤ 4 at lx
  simp only [value, zero_add] at vx
  rcases hr with ⟨hs, rfl⟩ | ⟨_, ys, hy, hr⟩
  · exact ⟨nx, lx, hs, by simp [remaining, total_append, vx, add_assoc]⟩
  obtain ⟨ny, ly, vy⟩ := accumulate_spec hk.sum hk.product hk.separated nx hy
  change ys.length ≤ xs.length + 8 at ly
  rw [vx] at vy
  rcases hr with ⟨hs, rfl⟩ | ⟨_, hz, hf⟩
  · exact ⟨ny, by change ys.length ≤ 12; omega, hs, by simp [remaining, vy]⟩
  obtain ⟨nz, lz, vz⟩ := accumulate_spec hk.sum hk.product hk.separated ny hz
  change r.words.length ≤ ys.length + 4 at lz
  rw [hf]
  exact ⟨nz, by change r.words.length ≤ 16; omega, by simp [remaining, Safe],
    by simp [remaining, total, vz, vy]⟩

theorem zero_tails (hk : Laws k) (hx : k.ops.val d.ax.lo = 0) (hy : k.ops.val d.ay.lo = 0)
    (hu : k.ops.val d.bx.lo = 0) (hv : k.ops.val d.by'.lo = 0)
    (h : accumulate? k.ops [] (heads k d) = some xs) :
    stages? k d = some ⟨.heads, xs⟩ := by
  refine stages_iff.mpr ⟨xs, h, .inl ⟨?_, rfl⟩⟩
  simp [Safe, remaining, cross, tails, Orient2d.Small, hk.neg, hx, hy, hu, hv]

end Silmaril.Proofs.Numeric.Expansion.Orient2d
