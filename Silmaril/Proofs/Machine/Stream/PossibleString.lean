module

public import Silmaril.Machine.Stream.PossibleString.Defs
import Silmaril.Prelude.Stream.Thms
import Init.Omega

/-! Proofs for `Silmaril.Machine.Stream.PossibleString.Thms`. -/

public section

namespace Silmaril.Proofs.Machine.Stream.PossibleString

open Silmaril.Cellwise
open Silmaril.PossibleString
open Silmaril.Streams
open Silmaril.Machine.HDD (File)

namespace ByteObservation

open Silmaril.PossibleString.ByteObservation

theorem mem_toPoint (m : ByteObservation) (i : Nat) (b : UInt8) :
    b ∈ m.toPoint i ↔ m i = some b := by
  cases h : m i <;> simp [toPoint, h, eq_comm]

theorem toPoint_eq_empty (m : ByteObservation) (i : Nat) :
    m.toPoint i = ∅ ↔ m i = none := by
  cases h : m i <;> simp [toPoint, h]

theorem deterministic_toPoint (m : ByteObservation) : Deterministic m.toPoint := by
  intro i x hx y hy
  rw [mem_toPoint] at hx hy
  exact Option.some.inj (hx.symm.trans hy)

theorem support_toPoint (m : ByteObservation) :
    support m.toPoint = {i | (m i).isSome = true} := by
  ext i
  cases h : m i <;> simp [support, toPoint, h]

theorem toPoint_injective {m n : ByteObservation} (e : m.toPoint = n.toPoint) : m = n := by
  funext i
  have hi := congrFun e i
  cases hm : m i with
  | none => exact ((toPoint_eq_empty n i).1 (hi ▸ (toPoint_eq_empty m i).2 hm)).symm
  | some b => exact ((mem_toPoint n i b).1 (hi ▸ (mem_toPoint m i b).2 hm)).symm

theorem ofList_inj {xs ys : List UInt8} : ofList xs = ofList ys ↔ xs = ys :=
  ⟨fun e => List.ext_getElem? (congrFun e), fun e => e ▸ rfl⟩

theorem ofByteArray_eq_ofList (bytes : ByteArray) :
    ofByteArray bytes = ofList bytes.data.toList := by
  funext i
  simp only [ofByteArray, ofList, Array.getElem?_toList]
  by_cases hi : i < bytes.size
  · rw [getElem?_pos bytes i hi, getElem?_pos bytes.data i hi]
    rfl
  · rw [getElem?_neg bytes i hi, getElem?_neg bytes.data i hi]

theorem ofByteStream_eq_ofList (bytes : ByteStream) (logicalLength : Nat) :
    ofByteStream bytes logicalLength = ofList ((List.range logicalLength).map bytes.get) := by
  funext i
  by_cases hi : i < logicalLength <;> simp [ofByteStream, ofList, hi]

theorem ofByteAligned_eq_ofList (bytes : ByteAligned) :
    ofByteAligned bytes = ofList bytes.toBytes := by
  funext i
  by_cases hi : i < bytes.byteLength <;>
    simp [ofByteAligned, ofByteStream, ofList, ByteAligned.toBytes, hi]

theorem ofFixedBits_eq_none_iff {width : Nat} (bytes : FixedBits (8 * width)) (i : Nat) :
    ofFixedBits bytes i = none ↔ width ≤ i := by
  have hlen : bytes.toByteAligned.byteLength = width := by
    change bytes.val.bitLength / 8 = width
    rw [bytes.property]
    omega
  by_cases hi : i < width <;> simp [ofFixedBits, ofByteAligned, ofByteStream, hlen, hi]
  omega

theorem ofPage_eq_ofByteStream {h : Nat} (page : PageContent h) :
    ofPage page = ofByteStream page.toByteStream (2 ^ h) := by
  funext i
  by_cases hi : i < 2 ^ h
  · rw [ofPage, dite_eq_left hi, ofByteStream, ite_eq_left hi]
    exact congrArg some (PageContent.get_toByteStream page ⟨i, hi⟩).symm
  · simp [ofPage, ofByteStream, hi]

theorem ofPage_eq_ofFixedBits {h : Nat} (page : PageContent h) :
    ofPage page = ofFixedBits page.toFixedBits := by
  rw [ofPage_eq_ofByteStream]
  change _ = ofByteStream page.toByteStream.toBits.toBytes (8 * 2 ^ h / 8)
  rw [ByteStream.toBytes_toBits, Nat.mul_div_cancel_left _ (by decide)]

theorem ofFixedBits_eq_ofPage {h : Nat} (bits : FixedBits (8 * 2 ^ h)) :
    ofFixedBits bits = ofPage (PageContent.ofFixedBits bits) := by
  have hlen : bits.toByteAligned.byteLength = 2 ^ h := by
    change bits.val.bitLength / 8 = 2 ^ h
    rw [bits.property]
    omega
  funext i
  by_cases hi : i < 2 ^ h
  · rw [ofFixedBits, ofByteAligned, ofByteStream, ite_eq_left (by rw [hlen]; exact hi), ofPage,
      dite_eq_left hi]
    exact congrArg some (PageContent.read_ofFixedBits bits ⟨i, hi⟩).symm
  · rw [ofFixedBits, ofByteAligned, ofByteStream, ite_eq_right (by rw [hlen]; exact hi), ofPage,
      dite_eq_right hi]

theorem ofPage_inj {h : Nat} {p q : PageContent h} : ofPage p = ofPage q ↔ p = q := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have hr : ∀ i : Fin (2 ^ h), p.read i = q.read i := fun i => by
    have := congrFun e i
    simpa [ofPage, i.isLt] using this
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  exact Quotient.sound fun i hi => hr ⟨i, hi⟩

theorem ofFile_eq_ofList {pageLog : Nat} (file : File pageLog) :
    ofFile file = ofList file.toList := by
  funext i
  simp only [ofFile, ofList]
  rw [KBytes.get?_eq _ (File.wf_readRange file i 1), File.toList_readRange]
  cases h : file.toList[i]? <;> simp [List.getElem?_drop, h]

theorem ofFile_eq_ofByteStream {pageLog : Nat} (file : File pageLog) :
    ofFile file = ofByteStream file.toByteStream file.byteLength := by
  funext i
  rw [ofFile_eq_ofList]
  by_cases hi : i < file.byteLength
  · have hl : i < file.toList.length := by rwa [File.length_toList]
    simp [ofList, ofByteStream, hi, File.toByteStream, File.readByte_eq,
      List.getElem?_eq_getElem hl]
  · have hl : file.toList.length ≤ i := by rw [File.length_toList]; omega
    simp [ofList, ofByteStream, hi, List.getElem?_eq_none hl]

end ByteObservation

theorem spanCandidate_iff_sliceSpan? {source : KBytes} (hwf : source.wf = true)
    {span : Span.Absolute} {candidate : List UInt8} :
    spanCandidate source span candidate ↔
      ∃ result, source.sliceSpan? span = some result ∧ result.toList = candidate := by
  constructor
  · rintro ⟨hfit, rfl⟩
    refine ⟨source.slice span.start span.length, ?_, ?_⟩
    · exact (KBytes.sliceSpan?_eq_some_iff).2 ⟨hfit, rfl⟩
    · exact KBytes.toList_slice source span.start span.length hwf (by
        simpa [Span.Absolute.Fits, Span.Absolute.stop] using hfit)
  · rintro ⟨result, hresult, hcandidate⟩
    have hs := KBytes.sliceSpan?_spec hwf hresult
    exact ⟨(KBytes.sliceSpan?_eq_some_iff).1 hresult |>.1, by simpa [hcandidate] using hs.2.2⟩

end Silmaril.Proofs.Machine.Stream.PossibleString
