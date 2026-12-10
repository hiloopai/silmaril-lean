module

public import Silmaril.Numeric.Expansion.Linear.Defs
public import Silmaril.Numeric.Expansion.Thms
import Silmaril.Proofs.Numeric.Expansion.Linear.Arithmetic
import Silmaril.Proofs.Numeric.Expansion.Linear.Shape
import Silmaril.Proofs.Numeric.Expansion.Linear.Stream
import Silmaril.Proofs.Numeric.Expansion.Linear.Compression

/-! # Linear expansion contracts

Raw results have unconditional length bounds. Their value proofs use pair
exactness. Shape can either be checked in linear time or derived under
additional hypotheses on the incoming stream and transforms.
-/

public section

namespace Silmaril.Numeric.Expansion.Linear

variable {α : Type} {o : Ops α} {f : Fast α} {b : Bands α} {k : Level}
variable {xs ys zs : List α} {x y a q : α} {p : Pair α}

/-! ## Ordered fast transforms -/

theorem twoSum_fastExact (s : SumExact o) : FastExact o o.twoSum :=
  fun x y p _ h => s x y p h

theorem fastTwoSum_exact {add sub : α → α → Option α}
    (diff : ∀ x y h v l, |o.val y| ≤ |o.val x| → add x y = some h →
      sub h x = some v → sub y v = some l →
      o.val v = o.val h - o.val x ∧ o.val l = o.val y - o.val v) :
    FastExact o (fastTwoSum? add sub) :=
  Proofs.Numeric.Expansion.Linear.fastTwoSum_exact diff

theorem call_iff : call? o f x y = some p ↔ |o.val y| ≤ |o.val x| ∧ f x y = some p :=
  Proofs.Numeric.Expansion.Linear.call_iff

theorem fastGaps_separated (g : FastGaps o f b) : SumSeparated (upOps o f) b :=
  Proofs.Numeric.Expansion.Linear.fastGaps_separated g

/-! ## Linear validation -/

theorem valid_iff : valid o b k xs = true ↔ Shape o b k xs :=
  Proofs.Numeric.Expansion.Linear.valid_iff

theorem shape_normal (h : Shape o b k xs) : Normal o b xs :=
  Proofs.Numeric.Expansion.Linear.shape_normal h

theorem normal_shape (hb : Fits o b) (h : Normal o b xs) : Shape o b .normal xs :=
  Proofs.Numeric.Expansion.Linear.normal_shape hb h

theorem nonadjacent_strong (h : Shape o b .nonadjacent xs) : Shape o b .strong xs :=
  Proofs.Numeric.Expansion.Linear.nonadjacent_strong h

theorem one_bit (hb : Fits o b) (hn : o.val x ≠ 0) (h : b.high x = b.low x + 1) :
    |o.val x| = 2 ^ b.low x :=
  Proofs.Numeric.Expansion.Linear.one_bit hb hn h

/-! ## Fast expansion sum -/

theorem merge_value (o : Ops α) (xs ys : List α) :
    value o (merge o xs ys) = value o xs + value o ys :=
  Proofs.Numeric.Expansion.Linear.merge_value o xs ys

theorem merge_sorted (hb : Fits o b) (hx : Normal o b xs) (hy : Normal o b ys) :
    (merge o xs ys).Pairwise (fun x y => |o.val x| ≤ |o.val y|) :=
  Proofs.Numeric.Expansion.Linear.merge_sorted hb hx hy

theorem fastSumRaw_value (s : SumExact o) (e : FastExact o f)
    (h : fastSumRaw? o f xs ys = some zs) : value o zs = value o xs + value o ys :=
  Proofs.Numeric.Expansion.Linear.fastSumRaw_value s e h

theorem fastSumRaw_length (h : fastSumRaw? o f xs ys = some zs) :
    zs.length ≤ xs.length + ys.length :=
  Proofs.Numeric.Expansion.Linear.fastSumRaw_length h

/-- The first word is an unrestricted carry. The remaining merged words must be disjoint. -/
theorem fastSumRaw_normal (s : SumSeparated o b) (z : SumZero o)
    (g : SumSeparated (upOps o f) b) (hd : Disjoint o b (merge o xs ys).tail)
    (h : fastSumRaw? o f xs ys = some zs) : Normal o b zs :=
  Proofs.Numeric.Expansion.Linear.fastSumRaw_normal s z g hd h

theorem fastSum_iff :
    fastSum? o f b xs ys = some zs ↔ Shape o b .strong xs ∧ Shape o b .strong ys ∧
      fastSumRaw? o f xs ys = some zs ∧ Shape o b .strong zs :=
  Proofs.Numeric.Expansion.Linear.fastSum_iff

theorem fastSum_spec (s : SumExact o) (e : FastExact o f) (h : fastSum? o f b xs ys = some zs) :
    value o zs = value o xs + value o ys ∧ zs.length ≤ xs.length + ys.length ∧
      Shape o b .strong zs := by
  obtain ⟨_, _, hr, hn⟩ := fastSum_iff.mp h
  exact ⟨fastSumRaw_value s e hr, fastSumRaw_length hr, hn⟩

/-! ## Linear scale -/

theorem scaleRaw_value (s : SumExact o) (m : ProductExact o) (e : FastExact o f)
    (h : scaleRaw? o f xs a = some zs) : value o zs = value o xs * o.val a :=
  Proofs.Numeric.Expansion.Linear.scaleRaw_value s m e h

theorem scaleRaw_length (h : scaleRaw? o f xs a = some zs) : zs.length ≤ 2 * xs.length :=
  Proofs.Numeric.Expansion.Linear.scaleRaw_length h

/-- Sufficient even with zero residuals in the product stream. -/
theorem scaleRaw_normal (s : SumSeparated o b) (z : SumZero o)
    (g : SumSeparated (upOps o f) b)
    (hd : ∀ ws, components? o a xs = some ws → Disjoint o b ws)
    (h : scaleRaw? o f xs a = some zs) : Normal o b zs :=
  Proofs.Numeric.Expansion.Linear.scaleRaw_normal s z g hd h

theorem scale_iff {a : α} :
    scale? o f b k xs a = some zs ↔
      Shape o b k xs ∧ scaleRaw? o f xs a = some zs ∧ Shape o b k zs :=
  Proofs.Numeric.Expansion.Linear.scale_iff

theorem scale_spec (s : SumExact o) (m : ProductExact o) (e : FastExact o f)
    (h : scale? o f b k xs a = some zs) :
    value o zs = value o xs * o.val a ∧ zs.length ≤ 2 * xs.length ∧ Shape o b k zs := by
  obtain ⟨_, hr, hn⟩ := scale_iff.mp h
  exact ⟨scaleRaw_value s m e hr, scaleRaw_length hr, hn⟩

/-! ## Two-pass compression -/

theorem compressRaw_value (e : FastExact o f) (h : compressRaw? o f xs = some zs) :
    value o zs = value o xs :=
  Proofs.Numeric.Expansion.Linear.compressRaw_value e h

theorem compressRaw_length (h : compressRaw? o f xs = some zs) : zs.length ≤ xs.length :=
  Proofs.Numeric.Expansion.Linear.compressRaw_length h

theorem down_invariant (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b (x :: xs))
    (h : down? (downOps o f) x xs = some (q, zs)) :
    o.val q ≠ 0 ∧ b.low x ≤ b.low q ∧ Normal o b zs ∧
      ∀ z ∈ zs, |o.val q| + 2 ^ b.low x ≤ 2 ^ (b.low z - 1) :=
  Proofs.Numeric.Expansion.Linear.down_invariant hb tight e g hn h

/-- A priori nonadjacency. No test of the output list is assumed. -/
theorem compressRaw_nonadjacent (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b xs)
    (h : compressRaw? o f xs = some zs) : Shape o b .nonadjacent zs :=
  Proofs.Numeric.Expansion.Linear.compressRaw_nonadjacent hb tight e g hn h

/-- The magnitude guards on both passes are redundant under these hypotheses. -/
theorem compressRaw_eq_passes (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b (x :: xs)) :
    compressRaw? o f (x :: xs) =
      (down? { o with twoSum := f } x xs).bind fun r =>
        grow? { o with twoSum := fun a y => f y a } r.2 r.1 :=
  Proofs.Numeric.Expansion.Linear.compressRaw_eq_passes hb tight e g hn

theorem compress_iff :
    compress? o f b xs = some zs ↔
      Shape o b .normal xs ∧ compressRaw? o f xs = some zs ∧ Shape o b .nonadjacent zs :=
  Proofs.Numeric.Expansion.Linear.compress_iff

theorem compress_spec (e : FastExact o f) (h : compress? o f b xs = some zs) :
    value o zs = value o xs ∧ zs.length ≤ xs.length ∧ Shape o b .nonadjacent zs := by
  obtain ⟨_, hr, hn⟩ := compress_iff.mp h
  exact ⟨compressRaw_value e hr, compressRaw_length hr, hn⟩

theorem compress_of_raw (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b xs)
    (h : compressRaw? o f xs = some zs) : compress? o f b xs = some zs :=
  compress_iff.mpr ⟨normal_shape hb hn, h, compressRaw_nonadjacent hb tight e g hn h⟩

end Silmaril.Numeric.Expansion.Linear
