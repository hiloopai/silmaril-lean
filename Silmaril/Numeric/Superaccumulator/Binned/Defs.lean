module

public import Std.Data.ExtTreeMap

/-! # Sparse exact accumulation in units of a common binary quantum -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Binned

/-- A signed significand and its shift relative to the least quantum. -/
structure Term where
  index : Nat
  coeff : Int
  deriving DecidableEq, Repr

def Term.grid (t : Term) : Int := t.coeff * 2 ^ t.index

/-- The result uses the product of the two input quanta. -/
def Term.product (x y : Term) : Term :=
  ⟨x.index + y.index, x.coeff * y.coeff⟩

/-- The count includes zero inputs and survives cancellation. -/
structure Bin where
  count : Nat
  coeff : Int
  deriving DecidableEq, Repr

def Bin.plus (x y : Bin) : Bin := ⟨x.count + y.count, x.coeff + y.coeff⟩

/-- Absence is the identity, distinct from a visited bin with coefficient zero. -/
def combine : Option Bin → Option Bin → Option Bin
  | none, b => b
  | a, none => a
  | some a, some b => some (a.plus b)

/-- Only visited exponent indices are stored. Equality is extensional. -/
abbrev Acc := Std.ExtTreeMap Nat Bin

def deposit (a : Acc) (i : Nat) (b : Bin) : Acc :=
  a.alter i (fun old => combine old (some b))

def add (a : Acc) (t : Term) : Acc := deposit a t.index ⟨1, t.coeff⟩

/-- Combine only accumulators measured in the same quantum. -/
def merge (a b : Acc) : Acc := b.foldl deposit a

def reduce (ts : List Term) : Acc := ts.foldl add ∅

/-- Observe the exact integer grid value. Only this traversal expands the shifts. -/
def grid (a : Acc) : Int :=
  a.foldl (fun z i b => z + b.coeff * 2 ^ i) 0

/-- Bounds on the index and the unsigned significand magnitude. -/
def Term.Fits (last p : Nat) (t : Term) : Prop :=
  t.index ≤ last ∧ t.coeff.natAbs < 2 ^ p

/-- Occupied bins have positive counts and a coefficient bounded even without cancellation. -/
def Valid (last p : Nat) (a : Acc) : Prop :=
  ∀ i b, a[i]? = some b →
    i ≤ last ∧ 0 < b.count ∧ b.coeff.natAbs ≤ b.count * (2 ^ p - 1)

/-- Stream a fallible decomposition into the map, stopping at the first rejection. -/
def collect? {α : Type} (f : α → Option Term) (xs : List α) : Option Acc :=
  xs.foldlM (fun a x => (f x).map (add a)) ∅

end Silmaril.Numeric.Superaccumulator.Binned
