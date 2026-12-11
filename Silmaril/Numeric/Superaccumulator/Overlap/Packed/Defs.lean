module

public import Silmaril.Numeric.Superaccumulator.Overlap.Defs
public import Silmaril.Numeric.Superaccumulator.Defs

/-! # Packed binary64 sums with an overlapping integer and the shared IEEE summary -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Overlap.Packed

open Ieee754

/-- Special words contribute zero to the integer. Their original classification
is retained by `scalarSummary`, and they count towards both limits. -/
def term (x : Binary64) : Finite64 :=
  let f := x.fields
  if h : f.exp < 2047 then
    ⟨f.sign, ⟨f.exp, h⟩, ⟨f.frac, Nat.mod_lt _ (by decide)⟩⟩
  else ⟨false, 0, 0⟩

structure Acc where
  block : Block := empty
  summary : Summary := {}
  deriving DecidableEq, Repr

/-- The only dense materialization is at readout. -/
def Acc.read (a : Acc) : State .binary64 .sum :=
  ⟨value a.block.chunks, a.block.count, a.summary⟩

def Acc.add (a : Acc) (x : Binary64) : Acc :=
  ⟨push a.block (term x), a.summary.merge (scalarSummary x)⟩

def Acc.join? (a b : Acc) : Option Acc :=
  (merge? a.block b.block).map fun c => ⟨c, a.summary.merge b.summary⟩

def sum? (xs : List Binary64) : Option Acc :=
  if xs.length ≤ capacity then some (xs.foldl Acc.add {}) else none

/-- One rounding after the entire reduction. -/
def sumWith? (mode : RoundingMode) (xs : List Binary64) : Option (Result Binary64) :=
  (sum? xs).map fun a => a.read.finish mode

/-- Arbitrary partitions into sequential blocks and pairwise merges. -/
inductive Tree where
  | batch (xs : List Binary64)
  | join (left right : Tree)

def Tree.terms : Tree → List Binary64
  | .batch xs => xs
  | .join l r => l.terms ++ r.terms

def Tree.run? : Tree → Option Acc
  | .batch xs => sum? xs
  | .join l r => do
    let a ← l.run?
    let b ← r.run?
    a.join? b

end Silmaril.Numeric.Superaccumulator.Overlap.Packed
