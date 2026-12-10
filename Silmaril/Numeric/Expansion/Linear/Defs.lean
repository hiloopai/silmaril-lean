module

public import Silmaril.Numeric.Expansion.Defs

/-! # Linear expansion operations

The raw passes guard fast-two-sum operand order. The public checked
variants also validate bit separation in linear scans.
-/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Linear

abbrev Fast (α : Type) := α → α → Option (Pair α)

variable {α : Type} (o : Ops α) (f : Fast α) (b : Bands α)

/-- The three rounded operations of FAST-TWO-SUM, large operand first. -/
def fastTwoSum? (add sub : α → α → Option α) : Fast α := fun x y => do
  let h ← add x y
  let v ← sub h x
  return ⟨h, ← sub y v⟩

def FastExact : Prop :=
  ∀ x y p, |o.val y| ≤ |o.val x| → f x y = some p →
    o.val p.hi + o.val p.lo = o.val x + o.val y

/-- Reject a failed magnitude precondition before invoking the transform. -/
def call? (x y : α) : Option (Pair α) :=
  if |o.val y| ≤ |o.val x| then f x y else none

def downOps : Ops α := { o with twoSum := call? o f }
def upOps : Ops α := { o with twoSum := fun x y => call? o f y x }

/-- Stable linear merge. Ties are taken from the left. -/
def merge (xs ys : List α) : List α :=
  xs.merge ys (fun x y => decide (|o.val x| ≤ |o.val y|))

/-- Only the first addition uses fast-two-sum. The carry can then exceed
the magnitude of the next input. -/
def accumulate? : List α → Option (List α)
  | [] => some []
  | [x] => some (emit o x [])
  | x :: y :: xs => do
    let p ← call? o f y x
    return emit o p.lo (← grow? o xs p.hi)

def fastSumRaw? (xs ys : List α) : Option (List α) :=
  accumulate? o f (merge o xs ys)

def scaleFrom? (a q : α) : List α → Option (List α)
  | [] => some (emit o q [])
  | x :: xs => do
    let p ← o.twoProduct x a
    let t ← o.twoSum q p.lo
    let u ← call? o f p.hi t.hi
    return emit o t.lo (emit o u.lo (← scaleFrom? a u.hi xs))

def scaleRaw? (xs : List α) (a : α) : Option (List α) :=
  match xs with
  | [] => some []
  | x :: rest => do
    let p ← o.twoProduct x a
    return emit o p.lo (← scaleFrom? o f a p.hi rest)

/-- Descend with the carry first. Ascend with the frozen high word first. -/
def compressRaw? : List α → Option (List α)
  | [] => some []
  | x :: xs => do
    let (q, hs) ← down? (downOps o f) x xs
    grow? (upOps o f) hs q

/-- Increasing strengths of band separation. -/
inductive Level where
  | normal
  | strong
  | nonadjacent
  deriving DecidableEq, Repr

/-- Adjacent bands at the strong level must both be one bit wide. -/
def Link (k : Level) (x y : α) : Prop :=
  b.high x < b.low y ∨ (b.high x = b.low y ∧
    (k = .normal ∨ (k = .strong ∧ b.high x = b.low x + 1 ∧ b.high y = b.low y + 1)))

instance (k : Level) (x y : α) : Decidable (Link b k x y) := by
  unfold Link
  infer_instance

/-- The middle word of a triple cannot touch both neighbors. -/
def isolated (x : α) : List α → Bool
  | y :: z :: _ => decide (b.high x ≠ b.low y ∨ b.high y ≠ b.low z)
  | _ => true

/-- All-pairs specification. Positive widths rule out any contact
between nonconsecutive words. -/
def Shape (k : Level) : List α → Prop
  | [] => True
  | x :: xs => o.val x ≠ 0 ∧ b.low x < b.high x ∧ (∀ y ∈ xs, Link b k x y) ∧
      (k = .strong → isolated b x xs = true) ∧ Shape k xs

/-- Check only the next link and triple, never the entire suffix at each step. -/
def valid (k : Level) : List α → Bool
  | [] => true
  | x :: xs =>
    decide (o.val x ≠ 0 ∧ b.low x < b.high x) &&
    xs.head?.all (fun y => decide (Link b k x y)) &&
    decide (k = .strong → isolated b x xs = true) && valid k xs

def fastSum? (xs ys : List α) : Option (List α) :=
  if valid o b .strong xs && valid o b .strong ys then
    (fastSumRaw? o f xs ys).filter (valid o b .strong)
  else none

def scale? (k : Level) (xs : List α) (a : α) : Option (List α) :=
  if valid o b k xs then (scaleRaw? o f xs a).filter (valid o b k) else none

def compress? (xs : List α) : Option (List α) :=
  if valid o b .normal xs then (compressRaw? o f xs).filter (valid o b .nonadjacent)
  else none

/-- Ordered, nonoverlapping nonzero words. Zeros may occur anywhere
in the low/high stream of products. -/
def Disjoint (xs : List α) : Prop :=
  xs.Pairwise (fun x y => o.val x ≠ 0 → o.val y ≠ 0 → b.high x ≤ b.low y)

/-- Adding a zero on the right creates no residual. -/
def SumZero : Prop :=
  ∀ x y p, o.val y = 0 → o.twoSum x y = some p → o.val p.lo = 0

/-- The upper endpoint is one past the most significant bit. -/
def TightHigh : Prop :=
  ∀ x, o.val x ≠ 0 → 2 ^ (b.high x - 1) ≤ |o.val x|

/-- Local gap hypotheses for proving compression without checking the result.
Nonzero residuals end strictly below the high word and below the top
of the large operand. Both outputs inherit a lower bit boundary. -/
def FastGaps : Prop :=
  ∀ x y p, |o.val y| ≤ |o.val x| → f x y = some p →
    Inherits o b x y p.hi ∧ Inherits o b x y p.lo ∧
      (o.val p.lo ≠ 0 → o.val p.hi ≠ 0 ∧ b.high p.lo < b.low p.hi ∧ b.high p.lo < b.high x)

end Silmaril.Numeric.Expansion.Linear
