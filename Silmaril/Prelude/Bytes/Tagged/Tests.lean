module

import Silmaril.Prelude.Bytes.Tagged.Thms
import Silmaril.Prelude.SliceCert.Defs

/-! # Tagged byte trees: kernel-checked examples

Two differently tagged and shaped trees over the ASCII bytes `123`, a decimal recognizer
whose output is the same on both, a checked placement inside a larger source, a relative
child placement composed with it, and primary-partition checks of untrusted manifests.
-/

namespace Silmaril.TBytes.Tests

/-- Free producer tags: nothing relates them to the bytes. -/
inductive Tag where
  | num | digit | int | trivia
  deriving DecidableEq, Repr

/-- A logical CST: a number node over the digit tokens `1` and `23`. -/
def cst : TBytes Tag 3 := .node .num (.leaf .digit 1 0x31 (by decide)) (.leaf .digit 2 0x3332 (by decide))

/-- One token for the whole number. -/
def flat : TBytes Tag 3 := .leaf .int 3 0x333231 (by decide)

/-- The same bytes from an existing well-formed `KBytes`. -/
def fromK : TBytes Unit 3 := .ofKBytesN () (KBytesN.ofKBytes (.node 3 (.leaf 1 0x31) (.leaf 2 0x3332)) rfl)

example : cst.bytes = [0x31, 0x32, 0x33] ∧ flat.bytes = cst.bytes ∧ fromK.bytes = cst.bytes ∧
    cst.leafCount = 2 ∧ flat.leafCount = 1 ∧ cst.widths = [1, 2] := by decide

theorem cst_byteEq_flat : cst ≈ flat := by show cst.bytes = flat.bytes; decide

/-- A decimal recognizer: `some value` for a nonempty run of ASCII digits. -/
def parseDecimal (bs : List UInt8) : Option Nat :=
  if bs.isEmpty then none else
  bs.foldl (fun acc b => acc.bind fun v =>
    if 48 ≤ b.toNat ∧ b.toNat < 58 then some (10 * v + (b.toNat - 48)) else none) (some 0)

theorem parse_cst : parseDecimal cst.bytes = some 123 := by decide

/-- The observable parse output is unique on the byte denotation, although the tagged
syntax differs (`cst.leafCount ≠ flat.leafCount`). -/
theorem parse_flat_unique {y : Nat} (h : Recognizer.ofParse parseDecimal flat.bytes y) :
    y = 123 :=
  (Recognizer.output_unique (Recognizer.functional_ofParse parseDecimal) cst_byteEq_flat
    parse_cst h).symm

/-- The tag-erasing reader gives the same window on both trees. -/
theorem readLE_cst_flat : cst.readLE 1 2 = flat.readLE 1 2 :=
  readLE_invariant 1 2 trivial trivial cst_byteEq_flat

example : cst.readLE 1 2 = some 0x3332 ∧ cst.readLE 2 2 = none := by decide

/-! ## Placement: content is relative, position is a separate checked fact -/

/-- Two bytes of trivia, then `123`, as an existing rope. -/
def src : KBytes := .node 5 (.leaf 2 0x2020) (.leaf 3 0x333231)

theorem cst_placed : Placed src.toList 2 cst :=
  placed_of_placedCheck (w := 4096) (by decide)

/-- The digit token `23` sits at relative offset 1 inside the number. -/
def tok23 : TBytes Tag 2 := .leaf .digit 2 0x3332 (by decide)

theorem tok23_in_cst : Placed cst.bytes 1 tok23 := by
  refine ⟨by decide, by decide⟩

/-- Composed: the reused token definition at absolute offset `2 + 1`. -/
theorem tok23_placed : Placed src.toList 3 tok23 := cst_placed.trans tok23_in_cst

/-- The same placement is a `SliceCert.BoundsHold` fact for a named-slice registry. -/
theorem tok23_bounds : SliceCert.BoundsHold 3 (3 + 2) src.toList.length :=
  tok23_placed.bounds

/-- Moving `cst` elsewhere needs a new placement fact, not a new definition. -/
def moved : KBytes := .node 4 (.leaf 3 0x333231) (.leaf 1 0x20)

example : Placed moved.toList 0 cst := placed_of_placedCheck (w := 4096) (by decide)
example : placedCheck 4096 moved 1 cst = false := by decide

/-! ## Untrusted manifests: coverage and order are checked, not trusted -/

/-- Trivia, digits and a trailing gap token: an ordered lossless partition of `[0, 6)`. -/
example : partitionCheck 0 6 [⟨0, 2⟩, ⟨2, 1⟩, ⟨3, 2⟩, ⟨5, 1⟩] = true := by decide
/-- A gap is rejected (gaps must be explicit trivia tokens). -/
example : partitionCheck 0 6 [⟨0, 2⟩, ⟨3, 3⟩] = false := by decide
/-- Overlap and reordering are rejected. -/
example : partitionCheck 0 4 [⟨0, 2⟩, ⟨1, 3⟩] = false := by decide
example : partitionCheck 0 4 [⟨2, 2⟩, ⟨0, 2⟩] = false := by decide
/-- Zero-width tokens are rejected (the empty tree is the only empty representation). -/
example : partitionCheck 0 2 [⟨0, 0⟩, ⟨0, 2⟩] = false := by decide
/-- Every tree yields a valid partition at any start. -/
example : cst.leafSpans 2 = [⟨2, 1⟩, ⟨3, 2⟩] := by decide
example : partitionCheck 2 5 (cst.leafSpans 2) = true := partitionCheck_leafSpans cst 2

/-- Secondary views may overlap; they only need to fit. -/
example : (⟨1, 3⟩ : Span.Absolute).Fits 5 ∧ (⟨2, 3⟩ : Span.Absolute).Fits 5 := by decide

/-- A balanced offset index over the same leaves answers reads as the CST does. -/
example : (cst.toKBytes.canon 2).read 1 2 = KBytes.leVal [0x32, 0x33] :=
  read_canon 2 cst (by decide)

/-! ## Kernel rejections -/

/-- Same width, one changed byte (`124` for `123`). -/
def srcChanged : KBytes := .node 5 (.leaf 2 0x2020) (.leaf 3 0x343231)

example : placedCheck 4096 srcChanged 2 cst = false := by decide
/-- Out of bounds (`3 + 3 > 5`), a zero window width, and a malformed length cache. -/
example : placedCheck 4096 src 3 cst = false := by decide
example : placedCheck 0 src 2 cst = false := by decide
example : placedCheck 4096 (.node 9 (.leaf 2 0x2020) (.leaf 3 0x333231)) 2 cst = false := by
  decide
/-- A partition must end exactly at `stop`. -/
example : partitionCheck 0 3 [⟨0, 2⟩] = false ∧ partitionCheck 1 0 [] = false := by decide
/-- Every zero-length tree denotes no bytes (`empty` is the only constructor at index 0
reachable without a proof of `0 < 0`). -/
example (t : TBytes Tag 0) : t.bytes = [] := List.eq_nil_of_length_eq_zero (length_bytes t)
/-- Leaf digits above the width are ignored: byte equality is not term equality. -/
def flatHigh : TBytes Tag 3 := .leaf .int 3 0x99333231 (by decide)

example : flatHigh ≈ flat := by show flatHigh.bytes = flat.bytes; decide

end Silmaril.TBytes.Tests
