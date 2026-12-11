module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Fields

variable {src : LexSource} {i j : Nat} {bs : List UInt8} {t : Token}

/-- Relate the production singleton conversion to the standard scalar encoding. -/
private theorem utf8 (c : Char) : Lex.utf8Bytes c = String.utf8EncodeChar c := by
  have loop (b : ByteArray) (k : Nat) (r : List UInt8) :
      ByteArray.toList.loop b k r = r.reverse ++ b.data.toList.drop k := by
    fun_induction ByteArray.toList.loop b k r with
    | case1 k r h ih =>
      rw [ih, List.drop_eq_getElem_cons (show k < b.data.toList.length by simpa using h)]
      simp [ByteArray.get!, h]
    | case2 k r h =>
      have endPos : b.data.toList.length ≤ k := by simpa using Nat.le_of_not_lt h
      simp [List.drop_eq_nil_of_le endPos]
  simp [Lex.utf8Bytes, ByteArray.toList, loop, String.toUTF8_eq_toByteArray,
    String.toByteArray_singleton, List.utf8Encode]

private theorem push (acc : Array UInt8) (b : UInt8) (rest : List UInt8) :
    acc.push b ++ rest.toArray = acc ++ (b :: rest).toArray := by
  simp

public theorem stringBody (h : StringBody src.chars i j bs) (acc : Array UInt8) :
    Lex.string src i acc = .ok (acc ++ bs.toArray, j) := by
  induction h generalizing acc with
  | close h =>
    obtain ⟨hi,hc⟩ := Array.getElem_of_getElem? h
    rw [Lex.string]
    simp [hi,hc]
  | plain h valid _ ih =>
    obtain ⟨hi,hc⟩ := Array.getElem_of_getElem? h
    have nq := valid
    simp only [Lex.isStringChar, Bool.and_eq_true, bne_iff_ne] at nq
    rw [Lex.string]
    simp [hi, hc, nq.1.2, valid, ih, utf8, Array.append_assoc]
  | escape h hk esc _ ih =>
    obtain ⟨hi,hc⟩ := Array.getElem_of_getElem? h
    rw [Lex.string]
    cases esc <;>
      simp only [hi, ↓reduceDIte, hc, show ('\\' == '"') = false by decide,
        show Lex.isStringChar '\\' = false by decide, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, hk, ih, push] <;> rfl
  | hex h hx ha hb da db _ ih =>
    obtain ⟨hi,hc⟩ := Array.getElem_of_getElem? h
    rw [Lex.string]
    simp [hi, hc, show Lex.isStringChar '\\' = false by decide, hx, ha, hb, da, db, ih]
  | unicode h hu hl hn pos hr val _ ih =>
    obtain ⟨hi,hc⟩ := Array.getElem_of_getElem? h
    simp at val
    rw [Lex.string]
    simp [hi, hc, show Lex.isStringChar '\\' = false by decide, hu, hl, hn, pos, hr, val,
      ih, utf8, Array.append_assoc]

/-- Invert each successful branch of the production scanner. The six simple
escapes share one proof. All malformed branches return errors. -/
private theorem complete {out acc : Array UInt8} (h : Lex.string src i acc = .ok (out,j)) :
    ∃ bs, StringBody src.chars i j bs ∧ out = acc ++ bs.toArray := by
  fun_induction Lex.string src i acc with
  | case1 i acc cs hi c hq =>
    cases h
    exact ⟨[],.close (Array.getElem?_eq_some_iff.mpr ⟨hi, beq_iff_eq.mp hq⟩),by simp⟩
  | case2 i acc cs hi c _ valid ih =>
    obtain ⟨_,body,rfl⟩ := ih h
    exact ⟨_,.plain (c := c) (Array.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩) valid body,
      by simp [utf8, Array.append_assoc]⟩
  | case3 i acc cs hi c _ _ slash hk ih | case4 i acc cs hi c _ _ slash hk ih
  | case5 i acc cs hi c _ _ slash hk ih | case6 i acc cs hi c _ _ slash hk ih
  | case7 i acc cs hi c _ _ slash hk ih | case8 i acc cs hi c _ _ slash hk ih =>
    obtain ⟨_,body,rfl⟩ := ih h
    have hs := Array.getElem?_eq_some_iff.mpr ⟨hi, beq_iff_eq.mp slash⟩
    exact ⟨_,.escape hs hk (by constructor) body,push ..⟩
  | case9 i acc cs hi c _ _ slash hx a b hb ha valid ih =>
    obtain ⟨_,body,rfl⟩ := ih h
    have hs := Array.getElem?_eq_some_iff.mpr ⟨hi, beq_iff_eq.mp slash⟩
    simp only [Bool.and_eq_true] at valid
    exact ⟨_,.hex hs hx ha hb valid.1 valid.2 body,push ..⟩
  | case12 i acc cs hi c _ _ slash hu n valid u val ih =>
    obtain ⟨_,body,rfl⟩ := ih h
    have hs := Array.getElem?_eq_some_iff.mpr ⟨hi, beq_iff_eq.mp slash⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
    exact ⟨_,.unicode hs hu valid.1.1 rfl valid.1.2 valid.2 val body,
      by simp [utf8, Array.append_assoc]⟩
  | _ => cases h

public theorem scan_iff (acc : Array UInt8) :
    Lex.string src i acc = .ok (acc ++ bs.toArray, j) ↔ StringBody src.chars i j bs := by
  refine ⟨fun h => ?_, fun g => stringBody g acc⟩
  obtain ⟨xs,body,eq⟩ := complete h
  have : bs = xs := by simpa using congrArg Array.toList eq
  exact this.symm ▸ body

public theorem progress {cs : Array Char} (h : Quoted cs i j t) : i < j := by
  cases h with
  | string _ body =>
    suffices ∀ {a b bytes}, StringBody cs a b bytes → a < b by
      exact Nat.lt_trans (Nat.lt_succ_self _) (this body)
    intro a b bytes g
    induction g <;> omega
  | _ => omega

public theorem quoted (h : Quoted src.chars i j t) :
    Lex.step src i = .ok (some ⟨t,src.loc i j⟩, j) := by
  cases h with
  | string win body =>
    simp [Lex.step, win, stringBody body, bind, Except.bind]
  | plain win hc => simp [Lex.step, win, hc]
  | escape win hk esc => cases esc <;> simp [Lex.step, win, hk]
  | hex win ha hb valid => simp [Lex.step, win, ha, hb, Nat.not_lt.mpr valid]
  | @unicode n c win val =>
    simp only [Lex.step, win, show i + (n+6) - 2 = i+4+n by omega, val]

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields
