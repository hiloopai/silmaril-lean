module

public import Silmaril.Numeric.Superaccumulator.Binned.Packed.Defs
public import Silmaril.Numeric.Superaccumulator.Defs

/-! # Sparse reductions with the shared IEEE summary and one final rounding -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Binned

open Ieee754 Ieee754.Std

/-- Sum and dot use different units, even with the same format. -/
abbrev Input (F : Interchange) : Kind → Type
  | .sum => Binary F
  | .dot => Binary F × Binary F

def decompose (F : Interchange) : (k : Kind) → Input F k → Option Term
  | .sum => unpack?
  | .dot => fun xy => product? xy.1 xy.2

def summaryOf (F : Interchange) : (k : Kind) → Input F k → Summary
  | .sum => scalarSummary
  | .dot => fun xy => dotSummary xy.1 xy.2

/-- The global count includes all inputs. Bin counts include only finite terms. -/
structure Sparse (F : Interchange) (k : Kind) where
  bins : Acc := ∅
  count : Nat := 0
  summary : Summary := {}

variable {F : Interchange} {k : Kind}

def Sparse.push (a : Sparse F k) (x : Input F k) : Sparse F k :=
  let bins := match decompose F k x with
    | some t => add a.bins t
    | none => a.bins
  ⟨bins, a.count + 1, a.summary.merge (summaryOf F k x)⟩

def Sparse.merge (a b : Sparse F k) : Sparse F k :=
  ⟨Binned.merge a.bins b.bins, a.count + b.count, a.summary.merge b.summary⟩

def accumulate (F : Interchange) (k : Kind) (xs : List (Input F k)) : Sparse F k :=
  xs.foldl Sparse.push {}

def Sparse.toDense (a : Sparse F k) : State F k := ⟨grid a.bins, a.count, a.summary⟩

def Sparse.finish (a : Sparse F k) (mode : RoundingMode) : Result (Binary F) :=
  a.toDense.finish mode

def sumWith (mode : RoundingMode) (xs : List (Binary F)) : Result (Binary F) :=
  (accumulate F .sum xs).finish mode

def dotWith (mode : RoundingMode) (xs : List (Binary F × Binary F)) : Result (Binary F) :=
  (accumulate F .dot xs).finish mode

/-- Upper key bound for the finite bins of an indexed reduction. -/
def binLimit (F : Interchange) : Kind → Nat
  | .sum => maxShift F
  | .dot => maxShift F + maxShift F

/-- Magnitude bits per contribution before any count headroom. -/
def binBits (F : Interchange) : Kind → Nat
  | .sum => F.fmt.prec
  | .dot => F.fmt.prec + F.fmt.prec

/-- Dense leaf for the refinement statement. Unused by the sparse fold. -/
def denseInput (F : Interchange) : (k : Kind) → Input F k → State F k
  | .sum => ofScalar
  | .dot => ofPair

end Silmaril.Numeric.Superaccumulator.Binned
