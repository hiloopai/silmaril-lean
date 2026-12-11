module

/-! A normalized, little-endian block for exact sums of signed integer grid coefficients. -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Chunked

def base (w : Nat) : Int := 2 ^ w

/-- Exclusive positive limit for a signed block of `n + 1` words of positive width `w`. -/
def limit (w n : Nat) : Int := 2 ^ (w * n + (w - 1))

def Fits (w n : Nat) (z : Int) : Prop := -limit w n ≤ z ∧ z < limit w n
  deriving Decidable

/-- Exactly `n` unsigned low limbs and one signed high limb. All bit patterns are normalized. -/
inductive State (w : Nat) : Nat → Type
  | top (hi : BitVec w) : State w 0
  | cons {n : Nat} (lo : BitVec w) (rest : State w n) : State w (n + 1)
  deriving Repr, DecidableEq

variable {w n : Nat}

def zero (w : Nat) : (n : Nat) → State w n
  | 0 => .top 0
  | n + 1 => .cons 0 (zero w n)

/-- Interpretation only. Neither update reads the whole block as an integer. -/
def value {n : Nat} : State w n → Int
  | .top hi => hi.toInt
  | .cons lo rest => lo.toNat + base w * value rest

def negative {n : Nat} : State w n → Bool
  | .top hi => hi.msb
  | .cons _ rest => negative rest

/-- Reject signed high-word overflow before returning a state. -/
def top? (w : Nat) (z : Int) : Option (State w 0) :=
  let hi := BitVec.ofInt w z
  if hi.toInt = z then some (.top hi) else none

/-- Split off one nonnegative digit of the term and add the carry to its signed quotient. -/
def insert? {n : Nat} : State w n → Int → Option (State w n)
  | .top hi, z => top? w (hi.toInt + z)
  | .cons lo rest, z =>
    if z = 0 then some (.cons lo rest)
    else
      let t := lo.toNat + z % base w
      (insert? rest (z / base w + t / base w)).map (.cons (BitVec.ofInt w t))

/-- Ripple one carry through matching limbs. `merge?` starts with carry zero. -/
def mergeCarry? {n : Nat} : State w n → State w n → Int → Option (State w n)
  | .top a, .top b, c => top? w (a.toInt + b.toInt + c)
  | .cons a x, .cons b y, c =>
    let t := (a.toNat : Int) + b.toNat + c
    (mergeCarry? x y (t / base w)).map (.cons (BitVec.ofInt w t))

def merge? (x y : State w n) : Option (State w n) := mergeCarry? x y 0

def sum? (w n : Nat) (xs : List Int) : Option (State w n) :=
  xs.foldlM insert? (zero w n)

/-- The empty prefix is included. -/
def PrefixesFit (w n : Nat) (start : Int) (xs : List Int) : Prop :=
  ∀ pre, pre <+: xs → Fits w n (start + pre.sum)

/-- Sufficient order-independent budget, in units of the input grid. -/
def weight (xs : List Int) : Nat := (xs.map Int.natAbs).sum

/-- A partition into sequential blocks with an arbitrary binary reduction order. -/
inductive Tree
  | block (xs : List Int)
  | join (left right : Tree)

def Tree.terms : Tree → List Int
  | .block xs => xs
  | .join l r => l.terms ++ r.terms

def Tree.reduce? (w n : Nat) : Tree → Option (State w n)
  | .block xs => sum? w n xs
  | .join l r => do
    let x ← l.reduce? w n
    let y ← r.reduce? w n
    merge? x y

/-- Bounds on every sequential prefix in each block and the subtotal at every join. -/
def Tree.Safe (w n : Nat) : Tree → Prop
  | .block xs => PrefixesFit w n 0 xs
  | .join l r => l.Safe w n ∧ r.Safe w n ∧ Fits w n (l.terms.sum + r.terms.sum)

end Silmaril.Numeric.Superaccumulator.Chunked
