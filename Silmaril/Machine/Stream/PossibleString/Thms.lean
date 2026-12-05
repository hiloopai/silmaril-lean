module

public import Silmaril.Machine.Stream.PossibleString.Defs
import Silmaril.Proofs.Machine.Stream.PossibleString

/-! # Laws for partial byte observations

Every finite-source adapter commutes with `ByteObservation.ofList` of its
specification list, so two such sources are observationally equal exactly when they
hold the same logical bytes, values and length together (`ofList_inj`). Device
observations are therefore about logical contents, not layout: `ofFile_inj` compares
the logical byte lists of two files, and `ofPage_inj` identifies exactly the page
contents. Neither says anything about equality of trees or physical storage.

The adapters are dense, so for them `none` is exactly at or past the logical end
(`ofList_eq_none_iff`, `ofKBytes_eq_none_iff`, `ofFile_eq_none_iff`, ...), and a stored
zero reads `some 0` (`ofByteStream_eq_some_zero_iff`, `ofFile_eq_some_zero_iff`); the
zero-tailed readers return `0` in both cases. A generic `ByteObservation` may have
interior holes, so no such law is stated for it.
-/

@[expose] public section

namespace Silmaril.PossibleString.ByteObservation

open Silmaril.Cellwise
open Silmaril.Streams
open Silmaril.Machine.HDD (File)

/-! ## The possible-value view -/

@[simp] theorem mem_toPoint (m : ByteObservation) (i : Nat) (b : UInt8) :
    b ∈ m.toPoint i ↔ m i = some b :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.mem_toPoint m i b

@[simp] theorem toPoint_eq_empty (m : ByteObservation) (i : Nat) :
    m.toPoint i = ∅ ↔ m i = none :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.toPoint_eq_empty m i

theorem deterministic_toPoint (m : ByteObservation) : Deterministic m.toPoint :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.deterministic_toPoint m

theorem support_toPoint (m : ByteObservation) :
    support m.toPoint = {i | (m i).isSome = true} :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.support_toPoint m

theorem toPoint_injective : Function.Injective toPoint :=
  fun _ _ => Proofs.Machine.Stream.PossibleString.ByteObservation.toPoint_injective

/-! ## Lists -/

@[simp] theorem ofList_apply (bytes : List UInt8) (i : Nat) : ofList bytes i = bytes[i]? := rfl

theorem ofList_eq_none_iff (bytes : List UInt8) (i : Nat) :
    ofList bytes i = none ↔ bytes.length ≤ i := List.getElem?_eq_none_iff

/-- Observation by index determines the list. -/
theorem ofList_inj {xs ys : List UInt8} : ofList xs = ofList ys ↔ xs = ys :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofList_inj

/-! ## `ByteArray` and `KBytes` -/

theorem ofByteArray_eq_ofList (bytes : ByteArray) :
    ofByteArray bytes = ofList bytes.data.toList :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofByteArray_eq_ofList bytes

theorem ofByteArray_eq_none_iff (bytes : ByteArray) (i : Nat) :
    ofByteArray bytes i = none ↔ bytes.size ≤ i := by
  rw [ofByteArray_eq_ofList, ofList_eq_none_iff, Array.length_toList]; rfl

theorem ofByteArray_toByteArray (bytes : KBytes) :
    ofByteArray bytes.toByteArray = ofList bytes.toList :=
  ofByteArray_eq_ofList _

/-- The tree read is the list read for well-formed trees. -/
theorem ofKBytes_eq_ofList {bytes : KBytes} (hwf : bytes.wf = true) :
    ofKBytes bytes = ofList bytes.toList :=
  funext (KBytes.get?_eq bytes hwf)

/-- Reading a `KBytes` tree directly agrees with reading its `ByteArray`. -/
theorem ofKBytes_eq_ofByteArray {bytes : KBytes} (hwf : bytes.wf = true) :
    ofKBytes bytes = ofByteArray bytes.toByteArray :=
  (ofKBytes_eq_ofList hwf).trans (ofByteArray_toByteArray bytes).symm

/-- The cached length is the logical end, whatever the tree's leaves store; `wf` is
needed only to identify it with the list length (`ofKBytes_eq_ofList`). -/
theorem ofKBytes_eq_none_iff (bytes : KBytes) (i : Nat) :
    ofKBytes bytes i = none ↔ bytes.len ≤ i := by
  by_cases hi : i < bytes.len <;> simp [ofKBytes, KBytes.get?, hi]; omega

theorem ofKBytes_of_le (bytes : KBytes) {i : Nat} (hi : bytes.len ≤ i) :
    ofKBytes bytes i = none := (ofKBytes_eq_none_iff bytes i).2 hi

/-! ## Streams -/

theorem ofByteStream_of_lt (bytes : ByteStream) {logicalLength i : Nat} (hi : i < logicalLength) :
    ofByteStream bytes logicalLength i = some (bytes.get i) := ite_eq_left hi

theorem ofByteStream_of_le (bytes : ByteStream) {logicalLength i : Nat} (hi : logicalLength ≤ i) :
    ofByteStream bytes logicalLength i = none := ite_eq_right (Nat.not_lt_of_ge hi)

theorem ofByteStream_eq_none_iff (bytes : ByteStream) (logicalLength i : Nat) :
    ofByteStream bytes logicalLength i = none ↔ logicalLength ≤ i := by
  by_cases hi : i < logicalLength <;> simp [ofByteStream, hi]; omega

/-- A zero read is a stored zero before the logical end; EOF reads `none`. -/
theorem ofByteStream_eq_some_zero_iff (bytes : ByteStream) (logicalLength i : Nat) :
    ofByteStream bytes logicalLength i = some 0 ↔ i < logicalLength ∧ bytes.get i = 0 := by
  by_cases hi : i < logicalLength <;> simp [ofByteStream, hi]

theorem ofByteStream_eq_ofList (bytes : ByteStream) (logicalLength : Nat) :
    ofByteStream bytes logicalLength = ofList ((List.range logicalLength).map bytes.get) :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofByteStream_eq_ofList bytes logicalLength

theorem ofByteAligned_eq_ofList (bytes : ByteAligned) :
    ofByteAligned bytes = ofList bytes.toBytes :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofByteAligned_eq_ofList bytes

theorem ofByteAligned_eq_none_iff (bytes : ByteAligned) (i : Nat) :
    ofByteAligned bytes i = none ↔ bytes.byteLength ≤ i :=
  ofByteStream_eq_none_iff _ _ _

@[simp] theorem ofByteAligned_ofBytes (bytes : List UInt8) :
    ofByteAligned (ByteAligned.ofBytes bytes) = ofList bytes := by
  rw [ofByteAligned_eq_ofList, ByteAligned.toBytes_ofBytes]

theorem ofFixedBits_eq_ofList {width : Nat} (bytes : FixedBits (8 * width)) :
    ofFixedBits bytes = ofList bytes.toByteAligned.toBytes :=
  ofByteAligned_eq_ofList _

theorem ofFixedBits_eq_none_iff {width : Nat} (bytes : FixedBits (8 * width)) (i : Nat) :
    ofFixedBits bytes i = none ↔ width ≤ i :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofFixedBits_eq_none_iff bytes i

/-- Packed little-endian lanes are observed low lane first. -/
@[simp] theorem ofFixedBits_ofPackedLE {width : Nat} (x : PackedNat (8 * width)) :
    ofFixedBits (FixedBits.ofPackedLE x) = ofList x.toListLE := by
  rw [ofFixedBits_eq_ofList, FixedBits.toBytes_toByteAligned_ofPackedLE]

/-! ## Pages -/

theorem ofPage_of_lt {h : Nat} (page : PageContent h) {i : Nat} (hi : i < 2 ^ h) :
    ofPage page i = some (page.read ⟨i, hi⟩) := dite_eq_left hi

theorem ofPage_of_le {h : Nat} (page : PageContent h) {i : Nat} (hi : 2 ^ h ≤ i) :
    ofPage page i = none := dite_eq_right (Nat.not_lt_of_ge hi)

theorem ofPage_eq_none_iff {h : Nat} (page : PageContent h) (i : Nat) :
    ofPage page i = none ↔ 2 ^ h ≤ i := by
  by_cases hi : i < 2 ^ h <;> simp [ofPage, hi]; omega

theorem ofPage_eq_ofByteStream {h : Nat} (page : PageContent h) :
    ofPage page = ofByteStream page.toByteStream (2 ^ h) :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofPage_eq_ofByteStream page

/-- A page and its exact-length bit stream have the same byte observation. -/
theorem ofPage_eq_ofFixedBits {h : Nat} (page : PageContent h) :
    ofPage page = ofFixedBits page.toFixedBits :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofPage_eq_ofFixedBits page

/-- An exact-length bit stream and the page it denotes have the same byte observation. -/
theorem ofFixedBits_eq_ofPage {h : Nat} (bits : FixedBits (8 * 2 ^ h)) :
    ofFixedBits bits = ofPage (PageContent.ofFixedBits bits) :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofFixedBits_eq_ofPage bits

theorem ofPage_eq_ofList {h : Nat} (page : PageContent h) :
    ofPage page = ofList (PageContent.packedEquiv h page).toListLE := by
  rw [ofPage_eq_ofFixedBits, ofFixedBits_eq_ofList, PageContent.toBytes_toFixedBits]

/-- A concrete page is observed through its in-bounds reads, whatever its tree shape. -/
theorem ofPage_ofPage {h : Nat} (page : Machine.Page.Page h) :
    ofPage (PageContent.ofPage page) = ofList ((List.range (2 ^ h)).map page.read) := by
  rw [ofPage_eq_ofFixedBits, ofFixedBits_eq_ofList, PageContent.toBytes_ofPage]

/-- Page observation identifies exactly equal page contents (the quotient by in-bounds
reads), not equal page trees. -/
theorem ofPage_inj {h : Nat} {p q : PageContent h} : ofPage p = ofPage q ↔ p = q :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofPage_inj

/-! ## Disk files -/

/-- The clipped range reader observes exactly the logical byte list. -/
theorem ofFile_eq_ofList {pageLog : Nat} (file : File pageLog) :
    ofFile file = ofList file.toList :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofFile_eq_ofList file

theorem ofFile_eq_ofByteStream {pageLog : Nat} (file : File pageLog) :
    ofFile file = ofByteStream file.toByteStream file.byteLength :=
  Proofs.Machine.Stream.PossibleString.ByteObservation.ofFile_eq_ofByteStream file

theorem ofFile_eq_ofByteAligned {pageLog : Nat} (file : File pageLog) :
    ofFile file = ofByteAligned file.toByteAligned := by
  rw [ofFile_eq_ofList, ofByteAligned_eq_ofList, File.toBytes_toByteAligned]

/-- File observation compares logical bytes: values and length (`File.length_toList`)
together. It is not layout or physical equality: files with different page sizes,
tree heights, sparse zero subtrees or physical bytes past EOF can be equal here. -/
theorem ofFile_inj {pageLog otherLog : Nat} {f : File pageLog} {g : File otherLog} :
    ofFile f = ofFile g ↔ f.toList = g.toList := by
  rw [ofFile_eq_ofList, ofFile_eq_ofList, ofList_inj]

theorem byteLength_eq_of_ofFile_eq {pageLog otherLog : Nat} {f : File pageLog}
    {g : File otherLog} (e : ofFile f = ofFile g) : f.byteLength = g.byteLength := by
  rw [← File.length_toList, ← File.length_toList, ofFile_inj.1 e]

theorem ofFile_eq_none_iff {pageLog : Nat} (file : File pageLog) (i : Nat) :
    ofFile file i = none ↔ file.byteLength ≤ i := by
  rw [ofFile_eq_ofList, ofList_eq_none_iff, File.length_toList]

/-- `some 0` is a stored zero before EOF; `File.readByte` also returns `0` past EOF. -/
theorem ofFile_eq_some_zero_iff {pageLog : Nat} (file : File pageLog) (i : Nat) :
    ofFile file i = some 0 ↔ i < file.byteLength ∧ file.readByte i = 0 := by
  rw [ofFile_eq_ofByteStream, ofByteStream_eq_some_zero_iff]; rfl

end Silmaril.PossibleString.ByteObservation

namespace Silmaril.PossibleString

/-- A fitting span candidate is exactly the checked `KBytes.sliceSpan?` result. -/
theorem spanCandidate_iff_sliceSpan? {source : KBytes} (hwf : source.wf = true)
    {span : Span.Absolute} {candidate : List UInt8} :
    spanCandidate source span candidate ↔
      ∃ result, source.sliceSpan? span = some result ∧ result.toList = candidate :=
  Proofs.Machine.Stream.PossibleString.spanCandidate_iff_sliceSpan? hwf

end Silmaril.PossibleString
