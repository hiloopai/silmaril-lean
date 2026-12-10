module

public import Silmaril.Numeric.Superaccumulator.Chunked.Defs
public import Silmaril.Numeric.Superaccumulator.Defs

/-! Packed sums and dot products with immediate carries and one shared IEEE delivery. -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Chunked.Packed

open Ieee754 Ieee754.Std

/-- Format and operation fix the grid. Only the limbs hold the running coefficient. -/
structure Acc (F : Interchange) (k : Kind) (w n : Nat) where
  limbs : Chunked.State w n
  count : Nat
  summary : Summary
  deriving DecidableEq, Repr

variable {F : Interchange} {k : Kind} {w n : Nat} {α : Type}

def empty (F : Interchange) (k : Kind) (w n : Nat) : Acc F k w n :=
  ⟨zero w n, 0, {}⟩

/-- Insert one decoded term and retain its sign and exceptional classifications. -/
def Acc.push? (a : Acc F k w n) (t : Superaccumulator.State F k) : Option (Acc F k w n) :=
  (insert? a.limbs t.total).map fun s => ⟨s, a.count + t.count, a.summary.merge t.summary⟩

def Acc.merge? (a b : Acc F k w n) : Option (Acc F k w n) :=
  (Chunked.merge? a.limbs b.limbs).map fun s =>
    ⟨s, a.count + b.count, a.summary.merge b.summary⟩

/-- Reconstruct once at the delivery boundary. -/
def Acc.observe (a : Acc F k w n) : Superaccumulator.State F k :=
  ⟨value a.limbs, a.count, a.summary⟩

def Acc.finish (a : Acc F k w n) (mode : RoundingMode) : Result (Binary F) :=
  a.observe.finish mode

def block? (w n : Nat) (f : α → Superaccumulator.State F k) (xs : List α) :
    Option (Acc F k w n) :=
  xs.foldlM (fun a x => a.push? (f x)) (empty F k w n)

/-- Leaves are sequential blocks. A dot input is an intact pair of operands. -/
inductive Plan (α : Type)
  | block (xs : List α)
  | join (left right : Plan α)

def Plan.inputs : Plan α → List α
  | .block xs => xs
  | .join l r => l.inputs ++ r.inputs

/-- Specification only. Exposes the raw coefficients at each block for overflow analysis. -/
def Plan.grid (f : α → Superaccumulator.State F k) : Plan α → Tree
  | .block xs => .block (xs.map fun x => (f x).total)
  | .join l r => .join (l.grid f) (r.grid f)

def Plan.run? (w n : Nat) (f : α → Superaccumulator.State F k) : Plan α → Option (Acc F k w n)
  | .block xs => block? w n f xs
  | .join l r => do
    let a ← l.run? w n f
    let b ← r.run? w n f
    a.merge? b

def Plan.finish? (w n : Nat) (f : α → Superaccumulator.State F k) (mode : RoundingMode)
    (t : Plan α) : Option (Result (Binary F)) :=
  (t.run? w n f).map (·.finish mode)

def sumWith? (w n : Nat) (mode : RoundingMode) (xs : List (Binary F)) :
    Option (Result (Binary F)) :=
  (Plan.block xs).finish? w n ofScalar mode

def dotWith? (w n : Nat) (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    Option (Result (Binary F)) :=
  (Plan.block xs).finish? w n ofPair mode

/-- Number of low words sufficient for `m` inputs. Add one signed top word. Requires `w > 0`. -/
def lowWords (F : Interchange) (k : Kind) (w m : Nat) : Nat :=
  (width F k m - 1) / w

end Silmaril.Numeric.Superaccumulator.Chunked.Packed
