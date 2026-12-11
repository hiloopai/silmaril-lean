module

public import Silmaril.Logic.Lem.Surface.Lexer.Source.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position

public section

namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

private theorem hexDigit_iff {c n} : HexDigit c n ↔ n < 16 ∧ digit c = n := by
  unfold HexDigit digit
  simp only [Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower, Char.toLower, Char.toNat,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le]
  simp
  split <;> try omega
  split <;> try omega
  split <;> simp_all [UInt32.toNat_add] <;> omega

private theorem escape_spec {cs n k} (h : escape cs = some (n,k)) :
    EscapeCode (cs.take k) n := by
  cases cs with
  | nil => cases h
  | cons c tail =>
    simp only [escape] at h
    split at h <;> first | cases h; constructor | skip
    split at h
    · rename_i a b rest
      split at h
      · rename_i hh
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
        obtain ⟨⟨rfl, ha⟩, hb⟩ := hh
        cases h
        simpa [digits, Nat.mul_comm] using
          EscapeCode.hex (hexDigit_iff.mpr ⟨ha,rfl⟩) (hexDigit_iff.mpr ⟨hb,rfl⟩)
      · split at h
        · rename_i hh
          simp only [Bool.and_eq_true] at hh
          obtain ⟨⟨hc, ha⟩, hb⟩ := hh
          cases h
          have heq : digits 10 [c,a,b] =
              100*(c.toNat-48) + 10*(a.toNat-48) + (b.toNat-48) := by
            simp [digits, digit, hc, ha, hb]; omega
          simpa [heq] using EscapeCode.decimal hc ha hb
        · cases h
    · cases h

private theorem charLit_spec (cs : List Char) (n k) (h : charLit cs = some (n,k)) :
    cs.take k = cs.take (k-1) ++ ['\''] ∧ CharCode (cs.take (k-1)) n := by
  cases cs with
  | nil => simp [charLit] at h
  | cons c tail =>
    simp only [charLit] at h
    split at h
    · rename_i hc
      cases eq_of_beq hc
      cases e : escape tail with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨v, i⟩ := pair
        simp [e, guard] at h
        split at h <;> first | contradiction | simp at h
        rename_i he
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp he
        rw [← h.1, ← h.2, show i + 2 - 1 = i + 1 by omega]
        simp only [List.take_succ_cons, List.cons_append]
        exact ⟨by rw [List.take_succ_eq_append_getElem hi, he], .escape (escape_spec e)⟩
    · simp only [guard, beq_iff_eq] at h
      split at h <;> first | contradiction | simp at h
      split at h <;> first | contradiction | simp at h
      rename_i hc he
      cases tail with
      | nil => simp at he
      | cons d ds =>
        simp at he
        rw [← h.1, ← h.2]
        exact ⟨by simp [he], .plain hc⟩

private theorem plain_bytes (c : Char) (b : ByteArray) :
    (if c.toNat < 128 then b.push c.toNat.toUInt8 else b ++ (String.singleton c).toUTF8)
      = b ++ (String.singleton c).toUTF8 := by
  split
  · rename_i hc
    have h : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr
      (UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt_succ hc))
    rw [String.toUTF8, String.toByteArray_singleton, List.utf8Encode_singleton,
      String.utf8EncodeChar_eq_singleton h, ByteArray.append_toByteArray_singleton]
    rfl
  · rfl

-- The unconsumed suffix and accumulator differences describe just the
-- current body. Splices change the physical offset but neither accumulator.
private def BodyResult (a : Nat) (p : Position) (raw : String) (buf : ByteArray) (cs : List Char) :
    Except Diagnostic ((String × ByteArray) × Position × List Char) → Prop
  | .ok ((text,bytes),q,rest) => ∃ xs ys bs, cs = (xs ++ ['"']) ++ rest ∧
      q.offset = p.offset + byteSize (xs ++ ['"']) ∧ StringBody xs ys bs ∧
      text.toList = raw.toList ++ ys ∧ bytes.data.toList = buf.data.toList ++ bs
  | .error d => InRange a (p.offset + byteSize cs) d

private theorem BodyResult.prepend {a p q raw text buf bytes cs r} (h : BodyResult a q text bytes cs r)
    (us vs : List Char) (chunk : List UInt8) (hq : q.offset = p.offset + byteSize us)
    (ht : text.toList = raw.toList ++ vs) (hb : bytes.data.toList = buf.data.toList ++ chunk)
    (step : ∀ {xs ys bs}, xs <+: cs → StringBody xs ys bs →
      StringBody (us ++ xs) (vs ++ ys) (chunk ++ bs)) :
    BodyResult a p raw buf (us ++ cs) r := by
  cases r with
  | error => simpa [BodyResult, hq, Nat.add_assoc] using h
  | ok =>
    obtain ⟨xs, ys, bs, he, hq', hs, ht', hb'⟩ := h
    refine ⟨_, _, _, by simp [he], by simp [hq', hq, Nat.add_assoc],
      step (by rw [he, List.append_assoc]; exact List.prefix_append ..) hs, ?_, ?_⟩
    · simp [ht', ht]
    · simp [hb', hb]

private theorem splice_end {xs tail : List Char} (h : xs <+: tail.dropWhile ws) :
    xs.head?.any ws = false := by
  obtain ⟨rest, he⟩ := h
  have hw := List.head?_dropWhile_not ws tail
  rw [← he] at hw
  cases xs with
  | nil => rfl
  | cons => exact hw

private theorem body_spec (start p : Position) (raw : String) (bytes : ByteArray)
    (n : Nat) (cs : List Char) (hs : start.offset < p.offset) (hn : cs.length ≤ n) :
    BodyResult start.offset p raw bytes cs (stringBody start p raw bytes n cs) := by
  fun_induction stringBody start p raw bytes n cs
  case case1 | case2 => simp [BodyResult, InRange, hs]
  case case3 => exact ⟨[], [], [], rfl, by simp, .nil, by simp, by simp⟩
  case case4 c tail hw _ _ ih =>
    have ht := congrArg List.length (List.takeWhile_append_dropWhile (l := tail) (p := ws))
    simp only [List.length_cons, List.length_append] at hn ht
    have h := ih (by simp +zetaDelta; omega) (by omega)
    have hi : (c :: tail.takeWhile ws).all ws = true := by simp [hw, List.all_takeWhile]
    simpa using h.prepend ('\\' :: '\n' :: c :: tail.takeWhile ws) [] []
      (offset_by ..) (by simp) (by simp) (fun hp hd => .splice (by simp) hi (splice_end hp) hd)
  case case5 | case6 =>
    rename_i ih
    dsimp +zetaDelta only
    split
    · rename_i byte k he
      split
      · change InRange _ _ _
        exact prefix_error _ _ _ _ _ (Nat.le_of_lt hs) (List.take_prefix ..) _
      · have h := ih byte k (by simp; omega)
          (by simp only [List.length_drop, List.length_cons] at hn ⊢; omega)
        simpa only [List.cons_append, List.take_append_drop] using
          h.prepend ('\\' :: List.take k _) ('\\' :: List.take k _) [byte.toUInt8]
            (offset_by ..) (by simp [String.toList_push]) (by simp)
            (fun _ hd => .escape (escape_spec he) (by omega) hd)
    · change InRange _ _ _
      simp [InRange, Char.utf8Size_pos]; omega
  case case7 c cs hq he _ ih =>
    exact (ih (by simp; omega) (by simpa using hn)).prepend [c] [c]
      (Literal.stringBytes (String.singleton c)) (by simp) (by simp [String.toList_push])
      (by simp +zetaDelta [plain_bytes, Literal.stringBytes]) (fun _ hd => .plain hq he hd)

private theorem escape_complete {e n} (h : EscapeCode e n) (rest : List Char) :
    escape (e ++ rest) = some (n,e.length) := by
  cases h <;> try rfl
  case hex ha hb =>
    obtain ⟨hx, rfl⟩ := hexDigit_iff.mp ha
    obtain ⟨hy, rfl⟩ := hexDigit_iff.mp hb
    simp [escape, hx, hy, digits, Nat.mul_comm]
  case decimal a b c ha hb hc =>
    have hn : a ≠ 'x' := by rintro rfl; contradiction
    simp only [List.cons_append, List.nil_append, escape]
    split <;> try contradiction
    simp [hn, ha, hb, hc, digits, digit]; omega

private theorem escape_not_lf {e n} (h : EscapeCode e n) (rest : List Char) :
    (e ++ rest).head? ≠ some '\n' := by
  cases h <;> simp
  rintro rfl
  contradiction

@[simp] private theorem bytes_roundtrip (b : ByteArray) : b.data.toList.toByteArray = b := by
  apply ByteArray.ext
  simp

-- A physical body prefix consumes at most one step per scalar. The
-- boundary prevents a trailing splice from swallowing more indentation.
private theorem body_prefix {xs ys bs} (hd : StringBody xs ys bs)
    (rest : List Char) (hr : rest.head?.any ws = false)
    (start p : Position) (raw : String) (buf : ByteArray) (k : Nat) (hk : xs.length ≤ k) :
    ∃ j, k ≤ xs.length + j ∧ stringBody start p raw buf k (xs ++ rest) =
      stringBody start (advanceBy p xs) (raw ++ String.ofList ys) (buf ++ bs.toByteArray) j rest := by
  induction hd generalizing p raw buf k with
  | nil => exact ⟨k, by simp, by simp [advanceBy]⟩
  | @plain c xs ys bs hq he _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.cons_append]
      obtain ⟨j, hj, heq⟩ := ih (advance p c) (raw.push c) (buf ++ (String.singleton c).toUTF8) k (by simp at hk; omega)
      refine ⟨j, by simp; omega, ?_⟩
      rw [stringBody, plain_bytes, heq]
      · congr 1 <;> simp [← String.toList_inj, Literal.stringBytes, ByteArray.append_assoc]
      · exact hq
      · exact he
  | @escape e n xs ys bs he hn _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.cons_append, List.append_assoc]
      obtain ⟨j, hj, heq⟩ := ih (advanceBy p ('\\' :: e)) (raw.push '\\' ++ String.ofList e)
        (buf.push n.toUInt8) k (by simp at hk; omega)
      refine ⟨j, by simp; omega, ?_⟩
      rw [stringBody]
      · simp only [escape_complete he, show ¬ n > 255 by omega, ↓reduceIte,
          List.take_left, List.drop_left]
        rw [heq]
        congr 1 <;> simp [← String.toList_inj, ByteArray.ext_iff, advanceBy]
      · intro c tail hh
        exact escape_not_lf he _ (by rw [hh]; rfl)
  | @splice indent xs ys bs hne hw hend _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      cases indent with
      | nil => contradiction
      | cons c cs =>
        change (c :: cs).all ws = true at hw
        simp only [List.all_cons, Bool.and_eq_true] at hw
        simp only [List.cons_append, List.append_assoc]
        obtain ⟨j, hj, heq⟩ := ih (advanceBy p ('\\' :: '\n' :: c :: cs)) raw buf k (by simp at hk; omega)
        refine ⟨j, by simp; omega, ?_⟩
        rw [stringBody]
        have hz : (xs ++ rest).takeWhile ws = [] ∧
            (xs ++ rest).dropWhile ws = xs ++ rest := by
          cases xs with
          | nil => cases rest with
            | nil => exact ⟨rfl, rfl⟩
            | cons x xs => change ws x = false at hr; simp [hr]
          | cons x xs =>
            change ws x = false at hend
            simp [hend]
        have hs := List.all_eq_true.mp hw.2
        simp only [hw.1, ↓reduceIte, List.takeWhile_append_of_pos hs,
          List.dropWhile_append_of_pos hs, hz.1, hz.2, List.append_nil]
        rw [heq]
        simp [advanceBy]

-- Conversely, one more step than the body length suffices, even when
-- every step consumes only one character. The extra step reads the quote.
private theorem body_complete {xs ys bs} (hd : StringBody xs ys bs)
    (start p : Position) (raw : String) (buf : ByteArray) (k : Nat) (hk : xs.length < k) (rest : List Char := []) :
    stringBody start p raw buf k (xs ++ '"' :: rest) =
      .ok ((raw ++ String.ofList ys, buf ++ bs.toByteArray), advanceBy p (xs ++ ['"']), rest) := by
  obtain ⟨j, hj, he⟩ := body_prefix hd ('"' :: rest) rfl start p raw buf k (by omega)
  cases j with
  | zero => omega
  | succ => simp [he, stringBody, advanceBy]

theorem readStringBytes?_iff {body bytes} :
    readStringBytes? body = some bytes ↔ ∃ raw, StringBody body.toList raw bytes.data.toList := by
  let p : Position := {file := "<input>"}
  have hn : body.toList.length < body.utf8ByteSize + 1 := by
    simpa [byteSize, Nat.lt_add_one_iff] using length_le_size body.toList
  constructor
  · intro h
    have hb := body_spec p (advance p '"') "" .empty (body.utf8ByteSize + 1) (body.toList ++ ['"'])
      (by simp [Char.utf8Size_pos]) (by simp; omega)
    unfold readStringBytes? at h
    cases he : stringBody p (advance p '"') "" .empty (body.utf8ByteSize + 1) (body.toList ++ ['"']) with
    | error => simp [p] at he; simp [he, Except.toOption] at h
    | ok res =>
      obtain ⟨⟨text,b⟩,q,rest⟩ := res
      rw [he] at hb
      cases rest <;> simp [p] at he <;> simp [he, Except.toOption] at h
      obtain ⟨xs,ys,bs,hx,_,hd,_,hv⟩ := hb
      simp at hx hv
      exact ⟨ys, by simpa [hx, ← h, hv] using hd⟩
  · rintro ⟨raw, hd⟩
    have he := body_complete hd p (advance p '"') "" .empty _ hn
    simp [p] at he
    simp [readStringBytes?, he, Except.toOption]

private theorem hex_digitChar {n} (h : n < 16) : HexDigit n.digitChar n := by
  by_cases hn : n < 10
  · exact .inl ⟨hn, Nat.toNat_digitChar_of_lt_ten hn⟩
  · have : n.digitChar = 'a' ∨ n.digitChar = 'b' ∨ n.digitChar = 'c' ∨
        n.digitChar = 'd' ∨ n.digitChar = 'e' ∨ n.digitChar = 'f' := by simp; omega
    rcases this with he | he | he | he | he | he <;> rw [he] <;> simp at he <;> simp [HexDigit, he]

theorem escapeStringBytes_spec (bs : List UInt8) :
    StringBody (escapeStringBytes bs).toList (escapeStringBytes bs).toList bs := by
  simp only [escapeStringBytes, String.toList_ofList]
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    have h := b.toNat_lt
    have he := EscapeCode.hex (hex_digitChar (show b.toNat / 16 < 16 by omega))
      (hex_digitChar (show b.toNat % 16 < 16 by omega))
    rw [show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega] at he
    simpa using StringBody.escape he (by omega) ih

theorem spliced {xs raw bs} (h : StringBody xs raw bs) : StringBody raw raw bs := by
  induction h with
  | nil => exact .nil
  | plain hq he _ ih => exact .plain hq he ih
  | escape he hn _ ih => exact .escape he hn ih
  | splice _ _ _ _ ih => exact ih

theorem string_source {xs raw bs} (hd : StringBody xs raw bs) (filename : String) :
    let source := String.ofList ('"' :: xs ++ ['"'])
    ∃ q : Position, q.offset = source.utf8ByteSize ∧
      (tokenize filename source).toOption = (String.fromUTF8? bs.toByteArray).map (fun s =>
        #[⟨.literal (.str (String.ofList raw) s), ⟨{file := filename}, q⟩, .adjacent⟩,
          ⟨.eof, ⟨q,q⟩, .adjacent⟩]) := by
  let p : Position := {file := filename}
  let q := advanceBy (advance p '"') (xs ++ ['"'])
  have hk : xs.length < byteSize (xs ++ ['"']) := by
    have := length_le_size (xs ++ ['"'])
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hb := body_complete hd p (advance p '"') "" .empty _ hk
  have he : (String.ofList ('"' :: xs ++ ['"'])).utf8ByteSize = byteSize (xs ++ ['"']) + 1 := by
    change byteSize _ = _
    simp [show '"'.utf8Size = 1 from rfl, Nat.add_comm]
  refine ⟨q, ?_, ?_⟩
  · rw [he]; simp [q, p, show '"'.utf8Size = 1 from rfl, Nat.add_comm]
  rw [tokenize, he, String.toList_ofList, List.cons_append]
  rw [scan]
  · simp [ws, stringLit, p] at hb ⊢
    rw [hb]
    cases hv : String.fromUTF8? bs.toByteArray <;> simp [bind, Except.bind, hv, Except.toOption, scan, q, p]
  · simp

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
