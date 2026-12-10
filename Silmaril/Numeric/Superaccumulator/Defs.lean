module

public import Silmaril.Numeric.Ieee754.Defs

/-! # Dense exact sums and dot products of binary interchange words -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator

open Ieee754 Ieee754.Std

variable {F : Interchange}

inductive Kind where
  | sum
  | dot
  deriving DecidableEq, Repr

/-- The weight of bit zero in the dense integer. -/
def quantum (F : Interchange) : Kind → ℚ
  | .sum => 2 ^ F.fmt.qmin
  | .dot => (2 ^ F.fmt.qmin) ^ (2 : ℕ)

/-- Largest shift from bit zero to the low bit of a finite significand. -/
def maxShift (F : Interchange) : ℕ := F.expMax - 2

/-- Magnitude bits per term, before allowing for the sign or the term count. -/
def termBits (F : Interchange) : Kind → ℕ
  | .sum => F.t + 1 + maxShift F
  | .dot => 2 * (F.t + 1 + maxShift F)

/-- A sufficient two's-complement width for up to `n` terms. -/
def width (F : Interchange) (k : Kind) (n : ℕ) : ℕ :=
  termBits F k + Nat.clog 2 n + 1

/-- Signed significand, with no implicit leading bit at exponent zero.
Specials contribute zero to the integer and are tracked separately. -/
def significand (a : Binary F) : ℤ :=
  let b := a.fields
  if b.exp = F.expMax then 0 else
  let m := if b.exp = 0 then b.frac else 2 ^ F.t + b.frac
  if b.sign then -(m : ℤ) else (m : ℤ)

/-- Natural subtraction aligns subnormals and the first normal binade. -/
def shift (a : Binary F) : ℕ :=
  if a.fields.exp = F.expMax then 0 else a.fields.exp - 1

def scalarTerm (a : Binary F) : ℤ := significand a * 2 ^ shift a

/-- Multiply before alignment. No floating-point product is formed. -/
def dotTerm (a b : Binary F) : ℤ :=
  significand a * significand b * 2 ^ (shift a + shift b)

/-- Presence bits. Finite signs include zeros and are needed only at exact zero. -/
structure Summary where
  pos : Bool := false
  neg : Bool := false
  posInf : Bool := false
  negInf : Bool := false
  nan : Bool := false
  invalid : Bool := false
  deriving DecidableEq, Repr

def Summary.finite (neg : Bool) : Summary := { pos := !neg, neg }

def Summary.ofExact : Exact ℚ → Summary
  | .num s _ => .finite s
  | .inf s _ => { posInf := !s, negInf := s }
  | .nan inv => { nan := true, invalid := inv }

def Summary.merge (a b : Summary) : Summary :=
  ⟨a.pos || b.pos, a.neg || b.neg, a.posInf || b.posInf, a.negInf || b.negInf,
   a.nan || b.nan, a.invalid || b.invalid⟩

/-- The empty reduction gives +0. Preserve unanimous signs and resolve mixed
signs by the IEEE addition rule for cancellation. -/
def Summary.zeroSign (s : Summary) (mode : RoundingMode) : Bool :=
  s.neg && (!s.pos || decide (mode = .towardNegative))

/-- Invalid is sticky, even in the presence of a quiet NaN. -/
def Summary.outcome (s : Summary) (mode : RoundingMode) (v : ℚ) : Exact ℚ :=
  if s.invalid || (s.posInf && s.negInf) then .nan true
  else if s.nan then .nan false
  else if s.posInf || s.negInf then .inf s.negInf false
  else ofSigned v (s.zeroSign mode)

/-- Finite inputs require only field operations during accumulation. -/
def scalarSummary (a : Binary F) : Summary :=
  if a.fields.exp = F.expMax then .ofExact (exactConvert a.datum)
  else .finite a.fields.sign

def dotSummary (a b : Binary F) : Summary :=
  if a.fields.exp = F.expMax ∨ b.fields.exp = F.expMax then
    .ofExact (exactMul a.datum b.datum)
  else .finite (a.fields.sign ^^ b.fields.sign)

/-- The indices prevent merging different grids. Count includes special terms. -/
structure State (F : Interchange) (kind : Kind) where
  total : ℤ := 0
  count : ℕ := 0
  summary : Summary := {}
  deriving DecidableEq, Repr

variable {k : Kind}

def ofScalar (a : Binary F) : State F .sum := ⟨scalarTerm a, 1, scalarSummary a⟩

def ofProduct (a b : Binary F) : State F .dot := ⟨dotTerm a b, 1, dotSummary a b⟩

def ofPair (p : Binary F × Binary F) : State F .dot := ofProduct p.1 p.2

def State.merge (a b : State F k) : State F k :=
  ⟨a.total + b.total, a.count + b.count, a.summary.merge b.summary⟩

def State.value (a : State F k) : ℚ := (a.total : ℚ) * quantum F k

def State.outcome (a : State F k) (mode : RoundingMode) : Exact ℚ :=
  a.summary.outcome mode a.value

def State.finish (a : State F k) (mode : RoundingMode) : Result (Binary F) :=
  Binary.deliver F mode (a.outcome mode)

/-- The linear bound composes at each merge, including when the count is zero. -/
def State.Bounded (a : State F k) : Prop :=
  |a.total| ≤ (a.count : ℤ) * (2 ^ termBits F k - 1)

/-- Tail-recursive reduction without allocating a list of dense terms. -/
def reduce {α : Type} (f : α → State F k) (xs : List α) : State F k :=
  xs.foldl (fun acc x => acc.merge (f x)) {}

/-- Permitted parallel reductions. A join combines disjoint sublists, with
multiplicities preserved by permutation. -/
inductive Reduction {α : Type} (f : α → State F k) : List α → State F k → Prop
  | empty : Reduction f [] {}
  | leaf (x : α) : Reduction f [x] (f x)
  | join {xs ys a b} : Reduction f xs a → Reduction f ys b →
      Reduction f (xs ++ ys) (a.merge b)
  | reorder {xs ys a} : Reduction f xs a → xs.Perm ys → Reduction f ys a

def sumState (xs : List (Binary F)) : State F .sum := reduce ofScalar xs

def dotState (xs : List (Binary F × Binary F)) : State F .dot := reduce ofPair xs

def sumWith (mode : RoundingMode) (xs : List (Binary F)) : Result (Binary F) :=
  (sumState xs).finish mode

def dotWith (mode : RoundingMode) (xs : List (Binary F × Binary F)) : Result (Binary F) :=
  (dotState xs).finish mode

/-! The reference uses decoded rational operands, independent of integer alignment. -/

def finitePart : Exact ℚ → ℚ
  | .num s m => Std.signed s m
  | _ => 0

def scalarSpec (a : Binary F) : Exact ℚ := exactConvert a.datum

def productSpec (p : Binary F × Binary F) : Exact ℚ := exactMul p.1.datum p.2.datum

def referenceSummary (es : List (Exact ℚ)) : Summary :=
  es.foldr (fun e s => (Summary.ofExact e).merge s) {}

def reference (mode : RoundingMode) (es : List (Exact ℚ)) : Exact ℚ :=
  (referenceSummary es).outcome mode (es.map finitePart).sum

end Silmaril.Numeric.Superaccumulator
