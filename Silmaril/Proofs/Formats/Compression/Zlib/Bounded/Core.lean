module

public import Silmaril.Formats.Compression.Zlib.Bounded.Defs

public section
namespace Silmaril.Proofs.Formats.Compression.Zlib.Bounded

open Silmaril.Formats.Compression
open Deflate Zlib Zlib.Bounded

/-- On valid input the result is exact, including the remaining reader.
On invalid input the size guard can fire before the parser discovers the error. -/
private def Agrees (budget start : Nat) (plain : Except DecompressError State)
    (checked : Except InflateError State) : Prop :=
  match plain with
  | .error _ => checked.toOption = none
  | .ok s => start ≤ s.1.size ∧
      checked = if s.1.size > budget then .error .outputLimit else .ok s

private theorem reserve {budget start next : Nat} {plain checked}
    (h : Agrees budget next plain checked) (le : start ≤ next) :
    Agrees budget start plain (if next > budget then .error .outputLimit else checked) := by
  cases plain with
  | error e => split <;> first | rfl | exact h
  | ok s =>
    obtain ⟨hs, eq⟩ := h
    refine ⟨Nat.le_trans le hs, ?_⟩
    split
    · simp [show s.1.size > budget by omega]
    · exact eq

theorem copy_size (d : Nat) (out : Array UInt8) (n : Nat) :
    (copyBackArr d out n).size = out.size + n := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => simp only [copyBackArr, ih, Array.size_push] <;> omega

theorem stored_size (out : Array UInt8) (r : LSBReader) (n : Nat) {s : State}
    (h : readStoredBytesArr out r n = .ok s) : s.1.size = out.size + n := by
  induction n generalizing out r with
  | zero => cases h; rfl
  | succ n ih =>
    rw [readStoredBytesArr] at h
    split at h
    · cases h
    · rw [ih _ _ h, Array.size_push] <;> omega

private theorem stored_append (out acc : Array UInt8) (r : LSBReader) (n : Nat) :
    readStoredBytesArr (out ++ acc) r n =
      (readStoredBytesArr acc r n).map (fun s => (out ++ s.1, s.2)) := by
  induction n generalizing acc r with
  | zero => rfl
  | succ n ih =>
    rw [readStoredBytesArr, readStoredBytesArr]
    cases r.readByte with
    | none => rfl
    | some p => simpa using ih (acc.push p.1) p.2

private theorem symbols_agree (budget : Nat) (li di : Array Nat) (lit dist : HuffmanTable)
    (fuel : Nat) (r : LSBReader) (out : Array UInt8) :
    Agrees budget out.size (decodeSymbolsFuelIdx li di lit dist fuel r out)
      (symbols budget li di lit dist fuel r out) := by
  induction fuel generalizing r out with
  | zero => rfl
  | succ fuel ih =>
    rw [decodeSymbolsFuelIdx, symbols, decodeStepIdx]
    cases readTokenIdx li di lit dist r out.size with
    | error => rfl
    | ok p =>
      obtain ⟨token, rest⟩ := p
      cases token with
      | eob => exact ⟨Nat.le_refl _, rfl⟩
      | literal b =>
        simp only [emitToken, growth, ← Array.size_push (xs := out) (v := b)]
        exact reserve (ih rest (out.push b)) (by simp)
      | lenDist len d =>
        simp only [emitToken, growth, ← copy_size d out len]
        exact reserve (ih rest (copyBackArr d out len)) (by simp [copy_size])

private theorem body_agree (budget btype : Nat) (r : LSBReader) (out : Array UInt8) :
    Agrees budget out.size (decompressBlockBodyArr btype r out) (body budget btype r out) := by
  unfold decompressBlockBodyArr body
  split
  · unfold decompressStoredArr
    cases storedHeader? r with
    | none => rfl
    | some p =>
      obtain ⟨len, rest⟩ := p
      have h := stored_append out #[] rest len
      simp only [Array.append_empty] at h
      simp only [h]
      cases e : readStoredBytesArr #[] rest len with
      | error =>
        by_cases over : out.size + len > budget <;> simp [over, Agrees, Except.map, Except.toOption]
      | ok p =>
        obtain ⟨bytes, r'⟩ := p
        have sz : bytes.size = len := by simpa using stored_size _ _ _ e
        simp [Agrees, Except.map, sz]
  · split
    · cases fixedLitLenTable <;> cases fixedDistTable <;>
        first | rfl | exact symbols_agree ..
    · split
      · cases readDynamicTables r with
        | error => rfl
        | ok p =>
          obtain ⟨lit, dist, rest⟩ := p
          exact symbols_agree ..
      · rfl

theorem body_fits {budget btype : Nat} {r : LSBReader} {out : Array UInt8} {s : State}
    (h : body budget btype r out = .ok s) : s.1.size ≤ budget := by
  have agree := body_agree budget btype r out
  rw [h] at agree
  cases e : decompressBlockBodyArr btype r out <;>
    simp [Agrees, e, Except.toOption] at agree
  grind

private theorem blocks_agree (budget fuel : Nat) (r : LSBReader) (out : Array UInt8) :
    Agrees budget out.size (decompressBlocksArr fuel r out) (blocks budget fuel r out) := by
  induction fuel generalizing r out with
  | zero => rfl
  | succ fuel ih =>
    rw [decompressBlocksArr, blocks]
    cases r.readBit with
    | none => rfl
    | some p =>
      obtain ⟨last, r1⟩ := p
      simp only
      cases r1.readBits 2 with
      | none => rfl
      | some p =>
        obtain ⟨btype, r2⟩ := p
        simp only
        have h := body_agree budget btype r2 out
        generalize decompressBlockBodyArr btype r2 out = x at h ⊢
        generalize body budget btype r2 out = y at h ⊢
        cases x with
        | error =>
          cases y with
          | error => rfl
          | ok => cases h
        | ok p =>
          obtain ⟨bytes, rest⟩ := p
          obtain ⟨sz, eq⟩ := h
          rw [eq]
          cases last with
          | true => by_cases over : bytes.size > budget <;> simp [Agrees, over, sz]
          | false =>
            have next := reserve (ih rest bytes) sz
            by_cases over : bytes.size > budget <;> simpa [over] using next

private def ResultAgrees (budget : Nat) (plain : Option ByteArray)
    (checked : Except InflateError ByteArray) : Prop :=
  match plain with
  | none => checked.toOption = none
  | some out => checked = if out.size > budget then .error .outputLimit else .ok out

private theorem result_agrees (budget : Nat) (bytes : ByteArray) :
    ResultAgrees budget (zlibDecompress bytes) (decompressBounded budget bytes) := by
  unfold zlibDecompress decompressBounded
  cases zlibCheckHeader bytes.data.toList with
  | none => rfl
  | some input =>
    rw [deflateTake_eq_deflateTakeFast]
    simp only [deflateTakeFast]
    let r : LSBReader := { buffer := 0, count := 0, input, totalRead := 0 }
    have h := blocks_agree budget (r.bitsLeft + 1) r #[]
    generalize decompressBlocksArr (r.bitsLeft + 1) r #[] = plain at h ⊢
    generalize blocks budget (r.bitsLeft + 1) r #[] = checked at h ⊢
    cases plain with
    | error =>
      cases checked with
      | error => rfl
      | ok => cases h
    | ok p =>
      obtain ⟨out, rest⟩ := p
      rw [h.2]
      simp only [Array.toArray_toList]
      by_cases over : out.size > budget <;>
        simp only [over, ↓reduceIte] <;>
        generalize rest.input = suffix <;>
        grind only [ResultAgrees, Except.toOption, ByteArray.size]

theorem decompressBounded_of_some {bytes out : ByteArray} (budget : Nat)
    (ok : zlibDecompress bytes = some out) :
    decompressBounded budget bytes =
      if out.size > budget then .error .outputLimit else .ok out := by
  simpa only [ok, ResultAgrees] using result_agrees budget bytes

theorem decompressBounded_iff (budget : Nat) (bytes out : ByteArray) :
    decompressBounded budget bytes = .ok out ↔
      zlibDecompress bytes = some out ∧ out.size ≤ budget := by
  have h := result_agrees budget bytes
  cases e : zlibDecompress bytes with
  | none =>
    rw [e] at h
    cases hc : decompressBounded budget bytes <;> simp_all [ResultAgrees, Except.toOption]
  | some data =>
    rw [decompressBounded_of_some budget e]
    split <;> simp_all <;> grind

end Silmaril.Proofs.Formats.Compression.Zlib.Bounded
