module

public import Silmaril.Numeric.Expansion.Integration.Orient2d.Defs
public import Silmaril.Numeric.Expansion.Predicate.Thms
import Silmaril.Proofs.Numeric.Expansion.Integration.Orient2d.Guard
import Silmaril.Proofs.Numeric.Expansion.Integration.Orient2d.Stages
import Silmaril.Proofs.Numeric.Expansion.Integration.Orient2d.Correctness

/-! # Adaptive expansion refinement and the total finite-input predicate -/

public section

namespace Silmaril.Numeric.Expansion.Orient2d

open Silmaril.Numeric.Ieee754

variable {F : Std.Interchange} {α : Type} {k : Backend F α} {d : Differences α}
variable {o : Ops α} {xs ys : List α} {ts : Terms α} {r : Result α}

section

variable {a : α} {b : Bands α}

theorem quantum_le (f : Fits o b) (hn : Normal o b (a :: xs)) :
    2 ^ b.low a ≤ |value o (a :: xs)| :=
  Proofs.Numeric.Expansion.Orient2d.quantum_le f hn

theorem safe_error (f : Fits k.ops k.bands) (hn : Normal k.ops k.bands xs)
    (h : Safe k xs ts) (hl : ts.length < 8) :
    total k.ops ts = 0 ∨ |total k.ops ts| < |value k.ops xs| :=
  Proofs.Numeric.Expansion.Orient2d.safe_error f hn h hl

theorem safe_sign (f : Fits k.ops k.bands) (z : k.ops.val k.ops.zero = 0)
    (hn : Normal k.ops k.bands xs) (h : Safe k xs ts) (hl : ts.length < 8) :
    sign (k.ops.val (leading k.ops xs)) = sign (value k.ops xs + total k.ops ts) :=
  Proofs.Numeric.Expansion.Orient2d.safe_sign f z hn h hl

theorem accumulate_spec (s : SumExact o) (m : ProductExact o) (sep : SumSeparated o b)
    (hn : Normal o b xs) (h : accumulate? o xs ts = some ys) :
    Normal o b ys ∧ ys.length ≤ xs.length + 2 * ts.length ∧
      value o ys = value o xs + total o ts :=
  Proofs.Numeric.Expansion.Orient2d.accumulate_spec s m sep hn h

theorem stages_iff : stages? k d = some r ↔ Reached k d r :=
  Proofs.Numeric.Expansion.Orient2d.stages_iff

theorem stages_spec (hk : Laws k) (h : stages? k d = some r) :
    Normal k.ops k.bands r.words ∧ r.words.length ≤ r.stage.limit ∧
    Safe k r.words (remaining k d r.stage) ∧
    value k.ops r.words + total k.ops (remaining k d r.stage) =
      total k.ops (heads k d) + total k.ops (cross k d) + total k.ops (tails k d) :=
  Proofs.Numeric.Expansion.Orient2d.stages_spec hk h

theorem zero_tails (hk : Laws k) (hx : k.ops.val d.ax.lo = 0) (hy : k.ops.val d.ay.lo = 0)
    (hu : k.ops.val d.bx.lo = 0) (hv : k.ops.val d.by'.lo = 0)
    (h : accumulate? k.ops [] (heads k d) = some xs) :
    stages? k d = some ⟨.heads, xs⟩ :=
  Proofs.Numeric.Expansion.Orient2d.zero_tails hk hx hy hu hv h

end

variable {a b c : Predicate.Point F}

theorem differences_spec (hk : Laws k) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    (h : differences? k a b c = some d) :
    k.ops.val d.ax.hi + k.ops.val d.ax.lo = Filter.value a.x - Filter.value c.x ∧
    k.ops.val d.ay.hi + k.ops.val d.ay.lo = Filter.value a.y - Filter.value c.y ∧
    k.ops.val d.bx.hi + k.ops.val d.bx.lo = Filter.value b.x - Filter.value c.x ∧
    k.ops.val d.by'.hi + k.ops.val d.by'.lo = Filter.value b.y - Filter.value c.y :=
  Proofs.Numeric.Expansion.Orient2d.differences_spec hk ha hb hc h

theorem decomposition (hk : Laws k) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    (h : differences? k a b c = some d) :
    Predicate.determinant a b c =
      total k.ops (heads k d) + total k.ops (cross k d) + total k.ops (tails k d) :=
  Proofs.Numeric.Expansion.Orient2d.decomposition hk ha hb hc h

theorem expand_spec (hk : Laws k) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    (h : expand? k a b c = some r) :
    Normal k.ops k.bands r.words ∧ r.words.length ≤ r.stage.limit ∧
    (r.stage = .full → value k.ops r.words = Predicate.determinant a b c) ∧
    sign (k.ops.val (leading k.ops r.words)) = Predicate.orientation a b c :=
  Proofs.Numeric.Expansion.Orient2d.expand_spec hk ha hb hc h

theorem refine_sound (hk : Laws k) : Predicate.Sound (refine k) :=
  Proofs.Numeric.Expansion.Orient2d.refine_sound hk

theorem orient2d_path (k : Backend F α) (a b c : Predicate.Point F) :
    (orient2d k a b c).map Predicate.Answer.path =
      if a.Finite ∧ b.Finite ∧ c.Finite then
        if (Predicate.estimate a b c).sign?.isSome then some .filter
        else if (expand? k a b c).isSome then some .refinement else some .exact
      else none :=
  Proofs.Numeric.Expansion.Orient2d.orient2d_path k a b c

/-- No assumption that the coordinate differences or products stay in range. -/
theorem orient2d_spec (hk : Laws k) (a b c : Predicate.Point F) :
    (orient2d k a b c).map Predicate.Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (Predicate.orientation a b c) else none :=
  Predicate.orient2dWith_spec (refine_sound hk) a b c

end Silmaril.Numeric.Expansion.Orient2d
