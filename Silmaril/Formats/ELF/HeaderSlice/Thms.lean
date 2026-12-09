module

public import Silmaril.Formats.ELF.HeaderSlice.Defs
import Silmaril.Proofs.Formats.ELF.HeaderSlice.Basic

public section

namespace Silmaril.Formats.ELF.HeaderSlice

/-- A successful reference read fits in exactly the unsigned range of its byte width. -/
theorem readLE_lt {byteAt : Nat → Option (BitVec 8)} {offset width value : Nat}
    (h : readLE byteAt offset width = some value) : value < 256 ^ width :=
  Proofs.Formats.ELF.HeaderSlice.readLE_lt h

/-- Readers that agree on the fixed fields give the same result for the same file size. -/
theorem decode_congr {left right : SliceReader} (agree : Agree left right) (fileSize : Nat) :
    decode left fileSize = decode right fileSize :=
  Proofs.Formats.ELF.HeaderSlice.decode_congr agree fileSize

/-- The accepted result is the decoded record and satisfies the header profile. -/
theorem decode_eq_some_iff {reader : SliceReader} {fileSize : Nat} {header : Header} :
    decode reader fileSize = some header ↔
      decodeFields reader = some header ∧ Valid fileSize header := by
  simp [decode, Option.filter_eq_some_iff]

/-- For a reader that agrees with the reference bytes on the fixed fields, checking a candidate
is equivalent to the header fact about those bytes. -/
theorem check_eq_true_iff {reader : SliceReader} {byteAt : Nat → Option (BitVec 8)}
    {fileSize : Nat} {header : Header} (agree : Agree reader (readLE byteAt)) :
    check reader fileSize header = true ↔ HeaderIs byteAt fileSize header := by
  simp only [check, decide_eq_true_eq, decode_congr agree, HeaderIs]

theorem HeaderIs.valid {byteAt : Nat → Option (BitVec 8)} {fileSize : Nat} {header : Header}
    (h : HeaderIs byteAt fileSize header) : Valid fileSize header :=
  (decode_eq_some_iff.mp h).2

/-- Fixed-field header uniqueness for one byte source and file size. -/
theorem headerIs_unique {byteAt : Nat → Option (BitVec 8)} {fileSize : Nat} {left right : Header}
    (first : HeaderIs byteAt fileSize left) (second : HeaderIs byteAt fileSize right) :
    left = right :=
  Option.some.inj (first.symm.trans second)

end Silmaril.Formats.ELF.HeaderSlice
