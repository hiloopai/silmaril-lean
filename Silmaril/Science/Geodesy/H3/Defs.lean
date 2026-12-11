module

public import Init.Data.BitVec.Lemmas

/-! # H3 v4.4.1 cell words

Field layout and validation rules from H3 v4.4.1. See
`docs/projects/numerics/geodesy-h3.md` for the pinned source and the checked API contract.
-/

@[expose] public section

namespace Silmaril.Science.Geodesy.H3

/-- A raw H3 word, which may encode an invalid cell or another mode. -/
abbrev Index := BitVec 64

/-- Bits 63 through 56, containing the high, mode and reserved fields. -/
def Index.header (word : Index) : BitVec 8 := word.extractLsb' 56 8

def Index.highBit (word : Index) : BitVec 1 := word.header.extractLsb' 7 1

def Index.mode (word : Index) : BitVec 4 := word.header.extractLsb' 3 4

def Index.reserved (word : Index) : BitVec 3 := word.header.extractLsb' 0 3

/-- Bits 55 through 52. All sixteen bit patterns are legal resolutions. -/
def Index.resolution (word : Index) : BitVec 4 := word.extractLsb' 52 4

/-- Bits 51 through 45. Only base cells 0 through 121 are legal. -/
def Index.baseCell (word : Index) : BitVec 7 := word.extractLsb' 45 7

/-- Bits 44 through 0. -/
def Index.digits (word : Index) : BitVec 45 := word.extractLsb' 0 45

/-- Slot `i` is the upstream digit for resolution `i + 1`. -/
def Index.digit (word : Index) (i : Fin 15) : BitVec 3 :=
  word.digits.extractLsb' (3 * (14 - i.val)) 3

/-- The v4.4.1 pentagon base cells. -/
def pentagonBases : List (BitVec 7) :=
  [4, 14, 24, 38, 49, 58, 63, 72, 83, 97, 107, 117]

/-- For a pentagon base, every active 1 must follow some nonzero digit. This allows
all-zero active paths, and also allows 1 after a leading digit in 2 through 6. -/
def Index.Valid (word : Index) : Prop :=
  word.highBit = 0 ∧ word.mode = 1 ∧ word.reserved = 0 ∧ word.baseCell.toNat < 122 ∧
  (∀ i : Fin 15, if i.val < word.resolution.toNat then word.digit i ≠ 7 else word.digit i = 7) ∧
  (word.baseCell ∈ pentagonBases → ∀ i : Fin 15,
    i.val < word.resolution.toNat → word.digit i = 1 →
    ∃ j : Fin 15, j < i ∧ word.digit j ≠ 0)

instance (word : Index) : Decidable word.Valid := by
  unfold Index.Valid
  infer_instance

def isValidCell (word : Index) : Bool := decide word.Valid

/-- Replace the resolution and set all digits beyond it to 7. This is the
parent operation when the input is valid and the target is at most its resolution. -/
def Index.atResolution (word : Index) (target : BitVec 4) : Index :=
  let suffix := (BitVec.allOnes (3 * (15 - target.toNat))).setWidth 45
  word.header ++ (target ++ (word.baseCell ++ (word.digits ||| suffix)))

inductive ParentError where
  | invalidCell
  | resolutionDomain
  | resolutionMismatch
  deriving DecidableEq, Repr

/-- Checked logical parent. Validate the input before applying the v4.4.1
resolution checks and parent update. -/
def cellToParent (word : Index) (target : Int) : Except ParentError Index :=
  if !isValidCell word then .error .invalidCell
  else if target < 0 ∨ 15 < target then .error .resolutionDomain
  else if word.resolution.toNat < target.toNat then .error .resolutionMismatch
  else .ok (word.atResolution (BitVec.ofNat 4 target.toNat))

end Silmaril.Science.Geodesy.H3
