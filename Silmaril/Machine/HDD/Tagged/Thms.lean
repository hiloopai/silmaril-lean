module

public import Silmaril.Machine.HDD.Tagged.Defs
public import Silmaril.Machine.HDD.Thms
public import Silmaril.Prelude.Bytes.Tagged.Thms
import Silmaril.Proofs.Machine.HDD.Tagged

/-! # Sparse disk images as tagged byte trees: laws

Reads of a file that denotes `t` are windows of `t.bytes` (clipped at EOF), padded reads
append zeros, and token-level placements inside `t` become HDD reads. The relation
respects the same-bytes setoid on `TBytes` in both directions.
-/

@[expose] public section

namespace Silmaril.Machine.HDD.File

open Silmaril.Proofs.Machine.HDD.Tagged

universe u v

variable {pageLog : Nat} {α : Type u} {β : Type v} {n : Nat} {f : File pageLog}

theorem denotes_of_check {w : Nat} {t : TBytes α n} (h : denotesCheck w f t = true) :
    f.Denotes t := denotes_of_denotesCheck h

namespace Denotes

variable {t : TBytes α n}

/-- EOF clipping: a range read is the window of the tree's bytes. -/
theorem toList_readRange (h : f.Denotes t) (off count : Nat) :
    (f.readRange off count).toList = (t.bytes.drop off).take count := by
  rw [File.toList_readRange, h.2]

/-- Tail padding: zeros fill the request past EOF. -/
theorem toList_readPadded (h : f.Denotes t) (off count : Nat) :
    (f.readPadded off count).toList =
      (t.bytes.drop off).take count ++ List.replicate (count - (n - off)) 0 := by
  rw [File.toList_readPadded, h.2, h.1]

/-- Byte reads agree with `Fin n → UInt8` inside the file and are zero outside it. -/
theorem readByte_eq (h : f.Denotes t) (i : Nat) :
    f.readByte i = if hi : i < n then t.toFn ⟨i, hi⟩ else 0 :=
  denotes_readByte h i

/-- Bounded slice agreement between the sparse reader and the erased tree. -/
theorem readRange_equiv_slice (h : f.Denotes t) {off w : Nat} (hw : off + w ≤ n) :
    f.readRange off w ≈ t.toKBytes.slice off w := by
  show (f.readRange off w).toList = (t.toKBytes.slice off w).toList
  rw [toList_readRange h, TBytes.toList_slice t hw]

/-- A token placed at relative offset `k` in `t` is read from the file at `k`. -/
theorem toList_readRange_placed (h : f.Denotes t) {k m : Nat} {c : TBytes β m}
    (hc : TBytes.Placed t.bytes k c) : (f.readRange k m).toList = c.bytes := by
  rw [toList_readRange h]; exact hc.2

/-- The relation respects the same-bytes setoid. -/
theorem congr (h : f.Denotes t) {t' : TBytes α n} (ht : t ≈ t') : f.Denotes t' :=
  ⟨h.1, h.2.trans ht⟩

/-- Two trees denoted by the same file have the same bytes. -/
theorem byteEq (h : f.Denotes t) {t' : TBytes α n} (h' : f.Denotes t') : t ≈ t' :=
  h.2.symm.trans h'.2

end Denotes

end Silmaril.Machine.HDD.File
