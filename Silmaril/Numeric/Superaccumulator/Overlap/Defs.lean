module

public import Init

/-!
# Overlapping signed chunks for finite binary64 sums

Chunk zero counts least subnormals. Only the specification and readout use
large integers. See `docs/projects/systems/compositional-isa/superaccumulator-overlap.md`.
-/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Overlap

def radix : Int := 4294967296
def width : Nat := 67
def budget : Nat := 2047
def capacity : Nat := 2 ^ 45

/-- Unpacked interchange fields. Exponent 2047 (infinities and NaNs) is excluded. -/
structure Finite64 where
  sign : Bool
  exp : Fin 2047
  frac : Fin (2 ^ 52)
  deriving DecidableEq, Repr

def signed (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else m

namespace Finite64

def mantissa (x : Finite64) : Nat :=
  if x.exp.val = 0 then x.frac.val else 2 ^ 52 + x.frac.val

/-- Truncated subtraction gives both subnormals and the first normal binade shift zero. -/
def shift (x : Finite64) : Nat := x.exp.val - 1

/-- Specification in units of 2^(-1074). Both zeros contribute zero. -/
def units (x : Finite64) : Int := signed x.sign (x.mantissa * 2 ^ x.shift)

def index (x : Finite64) : Nat := x.shift / 32
def scale (x : Finite64) : Nat := 2 ^ (x.shift % 32)
def cut (x : Finite64) : Nat := 2 ^ (32 - x.shift % 32)

/-- Mask before shifting so the intermediate product fits in 32 bits. -/
def low (x : Finite64) : Int := signed x.sign (x.mantissa % x.cut * x.scale)
def high (x : Finite64) : Int := signed x.sign (x.mantissa / x.cut)

end Finite64

/-- Little-endian Horner readout. Never called by the update or merge paths. -/
def value : List Int → Int
  | [] => 0
  | c :: cs => c + radix * value cs

/-- Update exactly the adjacent pair at index i. A missing pair leaves the list unchanged. -/
def deposit : List Int → Nat → Int → Int → List Int
  | a :: b :: cs, 0, l, h => (a + l) :: (b + h) :: cs
  | a :: cs, i + 1, l, h => a :: deposit cs i l h
  | cs, _, _, _ => cs

/-- Euclidean carry, including sign extension. The last chunk retains its sign. -/
def sweep : List Int → Int → List Int
  | [], _ => []
  | [c], k => [c + k]
  | c :: d :: cs, k =>
    let t := c + k
    t % radix :: sweep (d :: cs) (t / radix)

structure Block where
  chunks : List Int
  count : Nat
  pending : Nat
  deriving DecidableEq, Repr

def empty : Block := ⟨List.replicate width 0, 0, 0⟩

def normalize (b : Block) : Block := ⟨sweep b.chunks 0, b.count, 0⟩

def prepare (b : Block) : Block := if b.pending = budget then normalize b else b

/-- Raw step. Requires a valid block and room for one more term. -/
def push (b : Block) (x : Finite64) : Block :=
  let a := prepare b
  ⟨deposit a.chunks x.index x.low x.high, b.count + 1, a.pending + 1⟩

/-- Check total capacity once before streaming the batch into a valid block. -/
def accumulate? (b : Block) (xs : List Finite64) : Option Block :=
  if b.count + xs.length ≤ capacity then some (xs.foldl push b) else none

/-- Combine normalized operands chunkwise before the final sweep. -/
def combined (a b : Block) : List Int :=
  List.zipWith (· + ·) (normalize a).chunks (normalize b).chunks

def merge? (a b : Block) : Option Block :=
  if a.count + b.count ≤ capacity then
    some ⟨sweep (combined a b) 0, a.count + b.count, 0⟩
  else none

/-- Maximum finite magnitude in least-quantum units. -/
def maxTerm : Int := (((2 ^ 53 - 1) * 2 ^ 2045 : Nat) : Int)

def within (x limit : Int) : Prop := -limit ≤ x ∧ x ≤ limit

def fits64 (x : Int) : Prop := -(2 ^ 63) ≤ x ∧ x < 2 ^ 63

def room (pending : Nat) : Int := radix + (pending : Int) * (2 ^ 52 - 1)

def bounded (cs : List Int) (limit : Int) : Prop := ∀ c ∈ cs, within c limit

/-- Nonnegative digits below a signed top in [-radix, radix). -/
def normal : List Int → Prop
  | [] => True
  | [c] => -radix ≤ c ∧ c < radix
  | c :: d :: cs => 0 ≤ c ∧ c < radix ∧ normal (d :: cs)

/-- Every incoming carry and addition in the actual sweep fits a signed word. -/
def sweepSafe : List Int → Int → Prop
  | [], _ => True
  | [c], k => fits64 k ∧ fits64 (c + k)
  | c :: d :: cs, k => fits64 k ∧ fits64 (c + k) ∧ sweepSafe (d :: cs) ((c + k) / radix)

/-- Invariant at public operation boundaries. Capacity checks assume valid operands. -/
structure Valid (b : Block) : Prop where
  length : b.chunks.length = width
  total : b.count ≤ capacity
  pending : b.pending ≤ budget
  digits : bounded b.chunks (room b.pending)
  magnitude : within (value b.chunks) (b.count * maxTerm)

end Silmaril.Numeric.Superaccumulator.Overlap
