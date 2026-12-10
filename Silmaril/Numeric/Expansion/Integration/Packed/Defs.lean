module

public import Silmaril.Numeric.Expansion.Defs
public import Silmaril.Numeric.Expansion.Filter.Defs
public import Silmaril.Numeric.EFT.Add.Defs
public import Silmaril.Numeric.EFT.Product.Defs
public import Silmaril.Numeric.EFT.Product.Fused.Defs

/-! Packed binary64 pair operations for finite expansions. -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Integration.Packed

open Ieee754

/-- Both signed zeros and all subnormals are finite. -/
abbrev Finite (x : Binary64) : Prop := Filter.Finite x

def IsZero (x : Binary64) : Prop := x.fields.exp = 0 ∧ x.fields.frac = 0
instance (x : Binary64) : Decidable (IsZero x) := by unfold IsZero; infer_instance

/-- Total observation for the generic interface. Validate external words before
using list base cases, which can bypass both guarded pair operations. -/
abbrev val (x : Binary64) : ℚ := Filter.value x

/-- Unordered TwoSum requires a finite head and finite virtual addend. -/
def twoSum? (x y : Binary64) : Option (Pair Binary64) :=
  if Finite x ∧ Finite y ∧ Finite (x + y) ∧ Finite (x + y - x) then
    let s := EFT.Add.twoSum x y
    some ⟨s.hi, s.lo⟩
  else none

/-- Sufficient biased exponent window for Dekker's separately rounded TwoProd. -/
def ProductRange (x y : Binary64) : Prop :=
  (1 ≤ x.fields.exp ∧ x.fields.exp ≤ 2017) ∧ (1 ≤ y.fields.exp ∧ y.fields.exp ≤ 2017) ∧
    1076 ≤ x.fields.exp + y.fields.exp ∧ x.fields.exp + y.fields.exp ≤ 3067

instance (x y : Binary64) : Decidable (ProductRange x y) := by
  unfold ProductRange
  infer_instance

/-- Multiplication by either zero bypasses the splitter, but never the finite check. -/
def twoProduct? (x y : Binary64) : Option (Pair Binary64) :=
  if Finite x ∧ Finite y then
    if IsZero x ∨ IsZero y then some ⟨0, 0⟩
    else if ProductRange x y then
      let p := EFT.Product.twoProd x y
      some ⟨p.hi, p.lo⟩
    else none
  else none

def ops : Ops Binary64 := ⟨val, 0, twoSum?, twoProduct?⟩

/-- Guard arbitrary external input, then normalize by repeated grow from zero. -/
def normalize? (xs : List Binary64) : Option (List Binary64) :=
  if ∀ x ∈ xs, Finite x then sum? ops [] xs else none

/-- Read a normal expansion using only emptiness and the leading sign bit. -/
def sign (xs : List Binary64) : Ordering :=
  if xs.isEmpty then .eq else if (leading ops xs).fields.sign then .lt else .gt

/-- Move factors of two from the unsigned coefficient to the exponent. -/
def strip (n : ℕ) (e : ℤ) : ℕ × ℤ :=
  if n ≠ 0 ∧ n % 2 = 0 then strip (n / 2) (e + 1) else (n, e)
termination_by n

/-- Reduced significand and exponent, including the implicit bit only for normals. -/
def occupied (x : Binary64) : ℕ × ℤ :=
  if x.fields.exp = 0 then strip x.fields.frac (-1074)
  else strip (2 ^ 52 + x.fields.frac) ((x.fields.exp : ℤ) - 1 + -1074)

/-- Half-open occupied bit interval. Only nonzero finite words use its endpoints. -/
def bands : Bands Binary64 where
  low x := (occupied x).2
  high x := (occupied x).2 + ((occupied x).1.log2 + 1 : ℕ)

/-- Require a finite head and alignment of the product to the subnormal lattice.
The zero cases do not consult the bands. No exception flags are needed. -/
def fusedProduct? (x y : Binary64) : Option (Pair Binary64) :=
  if Finite x ∧ Finite y ∧ Finite (x * y) ∧
      (IsZero x ∨ IsZero y ∨ -1074 ≤ bands.low x + bands.low y) then
    let p := EFT.Product.Fused.twoProd x y
    some ⟨p.hi, p.lo⟩
  else none

/-- Opt in to a rounded multiplication with an explicitly fused correction. -/
def fusedOps : Ops Binary64 := { ops with twoProduct := fusedProduct? }

end Silmaril.Numeric.Expansion.Integration.Packed
