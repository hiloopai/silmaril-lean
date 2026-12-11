module

public import Silmaril.Numeric.Expansion.Integration.Orient2d.Defs
import Silmaril.Proofs.Numeric.Expansion.Integration.Orient2d.Guard
import Silmaril.Proofs.Numeric.Expansion.Integration.Orient2d.Stages
import Mathlib.Tactic.Ring

/-! Relate each partial expansion to the decoded signed double area. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Orient2d

open Silmaril.Numeric.Ieee754 hiding Result
open Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Orient2d

variable {F : Std.Interchange} {α : Type} {k : Backend F α} {d : Differences α}
variable {a b c : Predicate.Point F} {r : Result α}

theorem differences_spec (hk : Laws k) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    (h : differences? k a b c = some d) :
    k.ops.val d.ax.hi + k.ops.val d.ax.lo = Filter.value a.x - Filter.value c.x ∧
    k.ops.val d.ay.hi + k.ops.val d.ay.lo = Filter.value a.y - Filter.value c.y ∧
    k.ops.val d.bx.hi + k.ops.val d.bx.lo = Filter.value b.x - Filter.value c.x ∧
    k.ops.val d.by'.hi + k.ops.val d.by'.lo = Filter.value b.y - Filter.value c.y := by
  simp only [differences?, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, cx, _, cy, _, ax, _, hx, _, ay, _, hy, _, bx, _, hu, _, by', _, hv, rfl⟩ := h
  have diff {u v : Binary F} {x y : α} {p : Pair α} (fu : Filter.Finite u) (fv : Filter.Finite v)
      (rx : k.read? u = some x) (ry : k.read? v = some y)
      (hs : k.ops.twoSum x (k.neg y) = some p) :
      k.ops.val p.hi + k.ops.val p.lo = Filter.value u - Filter.value v := by
    rw [hk.sum _ _ _ hs, hk.neg, hk.read _ _ fu rx, hk.read _ _ fv ry, sub_eq_add_neg]
  exact ⟨diff ha.1 hc.1 ax cx hx, diff ha.2 hc.2 ay cy hy,
    diff hb.1 hc.1 bx cx hu, diff hb.2 hc.2 by' cy hv⟩

theorem decomposition (hk : Laws k) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    (h : differences? k a b c = some d) :
    Predicate.determinant a b c =
      total k.ops (heads k d) + total k.ops (cross k d) + total k.ops (tails k d) := by
  obtain ⟨hx, hy, hu, hv⟩ := differences_spec hk ha hb hc h
  rw [Predicate.determinant, ← hx, ← hy, ← hu, ← hv]
  simp only [heads, cross, tails, total, hk.neg]
  ring

theorem expand_spec (hk : Laws k) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    (h : expand? k a b c = some r) :
    Normal k.ops k.bands r.words ∧ r.words.length ≤ r.stage.limit ∧
    (r.stage = .full → value k.ops r.words = Predicate.determinant a b c) ∧
    sign (k.ops.val (leading k.ops r.words)) = Predicate.orientation a b c := by
  obtain ⟨d, hd, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hn, hl, hs, he⟩ := stages_spec hk hr
  rw [← decomposition hk ha hb hc hd] at he
  refine ⟨hn, hl, fun hf => ?_, ?_⟩
  · simpa [hf, remaining, total] using he
  · change _ = sign (Predicate.determinant a b c)
    rw [← he]
    apply safe_sign hk.fits hk.zero hn hs
    cases r.stage <;> simp [remaining, cross, tails]

theorem refine_sound (hk : Laws k) : Predicate.Sound (refine k) := by
  intro a b c s ha hb hc h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (expand_spec hk ha hb hc hr).2.2.2

theorem orient2d_path (k : Backend F α) (a b c : Predicate.Point F) :
    (orient2d k a b c).map Predicate.Answer.path =
      if a.Finite ∧ b.Finite ∧ c.Finite then
        if (Predicate.estimate a b c).sign?.isSome then some .filter
        else if (expand? k a b c).isSome then some .refinement else some .exact
      else none := by
  unfold orient2d Predicate.orient2dWith refine
  by_cases h : a.Finite ∧ b.Finite ∧ c.Finite
  · rw [ite_eq_left h, ite_eq_left h]
    cases (Predicate.estimate a b c).sign? <;> cases expand? k a b c <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

end Silmaril.Proofs.Numeric.Expansion.Orient2d
