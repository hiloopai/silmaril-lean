module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
public import Silmaril.Wasm.Wax.Full.LexInt.StringLit.Defs

@[expose] public section

/-! # Proofs: the production lexer reads `Render.stringLit` back

Three layers, each parametric in the bytes:

* **printer:** `(Render.stringLit bytes).toList = '"' :: body bytes ++ ['"']`, one `chunk` per
  byte (`render_byte`; `toDigits16` gives the two hexadecimal digits of a byte);
* **one chunk:** `Lex.string` at a chunk advances past it and pushes exactly that byte, for any
  prefix and any suffix (`string_chunk`; the escape branch reads `\xHL` back through
  `isHexDigit`/`hexVal` of `Nat.digitChar k`, `k < 16`);
* **the literal:** induction over the bytes ends at the closing quote (`string_body`), and the
  opening quote wins `best` (`LexInt.Steps.best_string`). For the literal alone, ASCII decoding
  makes offsets indices (`decode_ascii`, from `ConstLex.decode_off`), giving `lex_stringLit`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.StringLit

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt.StringLit
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU

/-! ## Digits -/

theorem digit_facts : ∀ k, k < 16 →
    isHexDigit (Nat.digitChar k) = true ∧ hexVal (Nat.digitChar k) = k ∧
      (Nat.digitChar k).toNat < 128 ∧ Nat.digitChar k ≠ '"' := by
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ =>
    first
    | rw [Nat.digitChar_eq_zero.2 rfl] | rw [Nat.digitChar_eq_one.2 rfl]
    | rw [Nat.digitChar_eq_two.2 rfl] | rw [Nat.digitChar_eq_three.2 rfl]
    | rw [Nat.digitChar_eq_four.2 rfl] | rw [Nat.digitChar_eq_five.2 rfl]
    | rw [Nat.digitChar_eq_six.2 rfl] | rw [Nat.digitChar_eq_seven.2 rfl]
    | rw [Nat.digitChar_eq_eight.2 rfl] | rw [Nat.digitChar_eq_nine.2 rfl]
    | rw [Nat.digitChar_eq_a.2 rfl] | rw [Nat.digitChar_eq_b.2 rfl]
    | rw [Nat.digitChar_eq_c.2 rfl] | rw [Nat.digitChar_eq_d.2 rfl]
    | rw [Nat.digitChar_eq_e.2 rfl] | rw [Nat.digitChar_eq_f.2 rfl]
    decide
  | _ + 16, hk => omega

theorem toDigits16 {n : Nat} (h : n < 256) :
    (if (String.ofList (Nat.toDigits 16 n)).length < 2 then
        "0" ++ String.ofList (Nat.toDigits 16 n)
      else String.ofList (Nat.toDigits 16 n)).toList =
      [Nat.digitChar (n / 16), Nat.digitChar (n % 16)] := by
  by_cases hn : n < 16
  · rw [Nat.toDigits_of_lt_base hn]
    simp [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  · rw [Nat.toDigits_of_base_le (by decide) (by omega),
      Nat.toDigits_of_lt_base (show n / 16 < 16 by omega)]
    simp

/-! ## The printer -/

theorem toNat_ofNat_byte {b : UInt8} (h : b < 0x7F) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have hb : b.toNat < 127 := UInt8.lt_iff_toNat_lt.mp h
  have hv : b.toNat.isValidChar := Or.inl (by omega)
  rw [Char.ofNat, dite_eq_left_of_eq_true (eq_true hv)]; rfl

/-- The printer's chunk for one byte is `chunk b`. -/
theorem render_byte (b : UInt8) :
    (if (b == 34 || b == 92) = true then
        toString "\\x" ++ toString
          (if (String.ofList (Nat.toDigits 16 b.toNat)).length < 2 then
            "0" ++ String.ofList (Nat.toDigits 16 b.toNat)
          else String.ofList (Nat.toDigits 16 b.toNat))
      else if (decide (32 ≤ b) && decide (b < 127)) = true then (Char.ofNat b.toNat).toString
      else toString "\\x" ++ toString
          (if (String.ofList (Nat.toDigits 16 b.toNat)).length < 2 then
            "0" ++ String.ofList (Nat.toDigits 16 b.toNat)
          else String.ofList (Nat.toDigits 16 b.toNat))).toList = chunk b := by
  have hd := toDigits16 b.toNat_lt
  have hesc : (toString "\\x" ++ toString
      (if (String.ofList (Nat.toDigits 16 b.toNat)).length < 2 then
        "0" ++ String.ofList (Nat.toDigits 16 b.toNat)
      else String.ofList (Nat.toDigits 16 b.toNat))).toList =
      ['\\', 'x', Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)] := by
    simp only [toString, String.toList_append, hd]; rfl
  generalize (toString "\\x" ++ toString
      (if (String.ofList (Nat.toDigits 16 b.toNat)).length < 2 then
        "0" ++ String.ofList (Nat.toDigits 16 b.toNat)
      else String.ofList (Nat.toDigits 16 b.toNat))) = E at hesc ⊢
  unfold chunk Verbatim
  have hV : (b != 34 && b != 92 && decide (32 ≤ b) && decide (b < 127)) =
      (!(b == 34 || b == 92) && (decide (32 ≤ b) && decide (b < 127))) := by
    simp only [bne, Bool.not_or, Bool.and_assoc]
  rw [hV]
  cases (b == 34 || b == 92) <;> cases (decide (32 ≤ b) && decide (b < 127)) <;> simp [hesc]

/-- **The printer's scalars.** -/
theorem stringLit_toList (bytes : List UInt8) :
    (Render.stringLit bytes).toList = '"' :: body bytes ++ ['"'] := by
  simp only [Render.stringLit, String.toList_append, String.toList_join, List.flatMap_map,
    render_byte]
  rfl

theorem stringLit_length (bytes : List UInt8) :
    (Render.stringLit bytes).length = (body bytes).length + 2 := by
  rw [← String.length_toList, stringLit_toList]; simp

theorem chunk_ascii (b : UInt8) : ∀ c ∈ chunk b, c.toNat < 128 := by
  unfold chunk
  split
  · rename_i hv
    simp only [Verbatim, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    have : b.toNat < 127 := UInt8.lt_iff_toNat_lt.mp hv.2
    rw [toNat_ofNat_byte hv.2]; omega
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have h1 := (digit_facts (b.toNat / 16) (by have := b.toNat_lt; omega)).2.2.1
    have h2 := (digit_facts (b.toNat % 16) (Nat.mod_lt _ (by decide))).2.2.1
    rcases hc with rfl | rfl | rfl | rfl <;> first | decide | assumption

/-- Every scalar of a rendered string literal is ASCII. -/
theorem stringLit_ascii (bytes : List UInt8) :
    ∀ c ∈ (Render.stringLit bytes).toList, c.toNat < 128 := by
  rw [stringLit_toList]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · decide
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp hc
    exact chunk_ascii b c hb
  · rw [List.mem_singleton.mp hc]; decide

/-! ## The lexer, one chunk at a time -/

theorem get_of {cs : Array Char} {pre w post : List Char} (h : cs.toList = pre ++ w ++ post)
    {k : Nat} (hk : k < w.length) : cs[pre.length + k]? = w[k]? := by
  rw [← Array.getElem?_toList, h, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk]

theorem get_of' {cs : Array Char} {pre w post : List Char} (h : cs.toList = pre ++ w ++ post)
    {k : Nat} (hk : k < w.length) (hlt : pre.length + k < cs.size) :
    cs[pre.length + k] = w[k] := by
  have := get_of h hk
  rw [Array.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hk] at this
  exact Option.some.inj this

theorem lt_of {cs : Array Char} {pre w post : List Char} (h : cs.toList = pre ++ w ++ post)
    {k : Nat} (hk : k < w.length) : pre.length + k < cs.size := by
  have := congrArg List.length h
  simp at this; omega

theorem verbatim_toNat {b : UInt8} (hv : Verbatim b = true) :
    32 ≤ b.toNat ∧ b.toNat < 127 ∧ b.toNat ≠ 34 ∧ b.toNat ≠ 92 := by
  simp only [Verbatim, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hv
  refine ⟨UInt8.le_iff_toNat_le.mp h3, UInt8.lt_iff_toNat_lt.mp h4, fun e => h1 ?_,
    fun e => h2 ?_⟩ <;> exact UInt8.toNat_inj.mp e

theorem utf8Bytes_byte {b : UInt8} (h : b < 0x7F) : utf8Bytes (Char.ofNat b.toNat) = [b] := by
  have hn := toNat_ofNat_byte h
  have hb : b.toNat < 127 := UInt8.lt_iff_toNat_lt.mp h
  simp only [utf8Bytes, String.toUTF8_eq_toByteArray, String.toByteArray_singleton]
  simp [List.utf8Encode, encodeChar_ascii
    (by omega : (Char.ofNat b.toNat).toNat < 128), hn]
  unfold ByteArray.toList
  rw [ByteArray.toList.loop, ByteArray.toList.loop]
  simp [ByteArray.size, ByteArray.get!]

theorem string_verbatim {src : LexSource} {pre post : List Char} {b : UInt8} (acc : Array UInt8)
    (hv : Verbatim b = true) (h : src.chars.toList = pre ++ [Char.ofNat b.toNat] ++ post) :
    Lex.string src pre.length acc = Lex.string src (pre.length + 1) (acc.push b) := by
  obtain ⟨h32, h127, h34, h92⟩ := verbatim_toNat hv
  have hlt := lt_of h (k := 0) (by simp)
  rw [Nat.add_zero] at hlt
  have hc : src.chars[pre.length] = Char.ofNat b.toNat := by
    simpa using get_of' h (k := 0) (by simp) (by simpa using hlt)
  have hn := toNat_ofNat_byte (UInt8.lt_iff_toNat_lt.mpr h127)
  have hq : Char.ofNat b.toNat ≠ '"' := fun e => h34 (by rw [← hn, e]; rfl)
  have hbs : Char.ofNat b.toNat ≠ '\\' := fun e => h92 (by rw [← hn, e]; rfl)
  have hs : isStringChar (Char.ofNat b.toNat) = true := by
    simp only [isStringChar, isControl, hn, bne_iff_ne, ne_eq, hq, hbs, Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_false_eq_true,
      and_true]
    exact ⟨by omega, by simp only [beq_eq_false_iff_ne, ne_eq]; omega⟩
  conv => lhs; rw [Lex.string]
  simp only [dite_eq_left_of_eq_true (eq_true hlt), hc, beq_iff_eq, hq, ↓reduceIte, hs,
    utf8Bytes_byte (UInt8.lt_iff_toNat_lt.mpr h127)]
  rfl

theorem string_escape {src : LexSource} {pre post : List Char} {b : UInt8} (acc : Array UInt8)
    (h : src.chars.toList = pre ++
      ['\\', 'x', Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)] ++ post) :
    Lex.string src pre.length acc = Lex.string src (pre.length + 4) (acc.push b) := by
  have hhi := digit_facts (b.toNat / 16) (by have := b.toNat_lt; omega)
  have hlo := digit_facts (b.toNat % 16) (Nat.mod_lt _ (by decide))
  have hlt := lt_of h (k := 0) (by simp)
  rw [Nat.add_zero] at hlt
  have hc : src.chars[pre.length] = '\\' := by
    simpa using get_of' h (k := 0) (by simp) (by simpa using hlt)
  have h1 : src.chars[pre.length + 1]? = some 'x' := by simpa using get_of h (k := 1) (by simp)
  have h2 : src.chars[pre.length + 2]? = some (Nat.digitChar (b.toNat / 16)) := by
    simpa using get_of h (k := 2) (by simp)
  have h3 : src.chars[pre.length + 3]? = some (Nat.digitChar (b.toNat % 16)) := by
    simpa using get_of h (k := 3) (by simp)
  have hv : (hexVal (Nat.digitChar (b.toNat / 16)) * 16 +
      hexVal (Nat.digitChar (b.toNat % 16))).toUInt8 = b := by
    rw [hhi.2.1, hlo.2.1, Nat.mul_comm, Nat.div_add_mod]; exact UInt8.ofNat_toNat
  conv => lhs; rw [Lex.string]
  have e1 : ('\\' == '"') = false := by decide
  have e2 : isStringChar '\\' = false := by decide
  simp only [dite_eq_left_of_eq_true (eq_true hlt), hc, h1, h2, h3, hhi.1, hlo.1, hv, e1, e2]
  simp

/-- **One chunk:** `Lex.string` at the start of `chunk b` pushes `b` and moves past the chunk,
whatever precedes and follows it. -/
theorem string_chunk {src : LexSource} {pre post : List Char} (b : UInt8) (acc : Array UInt8)
    (h : src.chars.toList = pre ++ chunk b ++ post) :
    Lex.string src pre.length acc =
      Lex.string src (pre.length + (chunk b).length) (acc.push b) := by
  unfold chunk at h ⊢
  cases hv : Verbatim b
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact string_escape acc h
  · simp only [hv, ↓reduceIte] at h ⊢
    exact string_verbatim acc hv h

/-! ## The whole literal -/

/-- **The body:** from the first scalar after the opening quote, `Lex.string` reads the chunks of
`bytes` back as `bytes` and stops past the closing quote. -/
theorem string_body {src : LexSource} : ∀ (bytes : List UInt8) (pre post : List Char)
    (acc : Array UInt8), src.chars.toList = pre ++ body bytes ++ '"' :: post →
    Lex.string src pre.length acc =
      .ok (acc ++ bytes.toArray, pre.length + (body bytes).length + 1)
  | [], pre, post, acc, h => by
    have := string_scan (src := src) [] pre post acc (by simpa [body] using h) rfl
    simpa [body] using this
  | b :: bytes, pre, post, acc, h => by
    have hb : body (b :: bytes) = chunk b ++ body bytes := rfl
    rw [hb] at h ⊢
    rw [string_chunk b acc (post := body bytes ++ '"' :: post) (by rw [h]; simp)]
    rw [show pre.length + (chunk b).length = (pre ++ chunk b).length by simp]
    rw [string_body bytes (pre ++ chunk b) post (acc.push b) (by rw [h]; simp)]
    simp [Nat.add_assoc]

/-- **The `STRING` step** for `Render.stringLit bytes` at any scalar index `pre.length`, followed
by any scalars `post`. -/
theorem step_stringLit {src : LexSource} {pre post : List Char} (bytes : List UInt8)
    (h : src.chars.toList = pre ++ (Render.stringLit bytes).toList ++ post) :
    Lex.step src pre.length =
      .ok (some ⟨.string bytes,
        src.loc pre.length (pre.length + (Render.stringLit bytes).length)⟩,
        pre.length + (Render.stringLit bytes).length) := by
  rw [stringLit_toList] at h
  rw [stringLit_length]
  obtain ⟨c1, post1, e⟩ : ∃ c1 post1, body bytes ++ '"' :: post = c1 :: post1 := by
    cases body bytes with
    | nil => exact ⟨_, _, rfl⟩
    | cons d ds => exact ⟨_, _, rfl⟩
  have hb := best_string (cs := src.chars) (pre := pre) (c1 := c1) (post := post1)
    (by rw [h, ← e]; simp)
  have hs := string_body (src := src) bytes (pre ++ ['"']) post #[] (by rw [h]; simp)
  simp only [List.length_append, List.length_singleton] at hs
  simp only [Lex.step, hb, hs, bind, Except.bind]
  simp only [Array.empty_append, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
  rw [show pre.length + 1 + (body bytes).length + 1 =
    pre.length + ((body bytes).length + 2) by omega]
  exact ⟨rfl, rfl⟩

/-- **One `Lex.run` step** over the literal: with one unit of fuel, the token is pushed and the
scan resumes past the closing quote. -/
theorem run_stringLit {src : LexSource} {pre post : List Char} (bytes : List UInt8) (fuel : Nat)
    (acc : Array LToken)
    (h : src.chars.toList = pre ++ (Render.stringLit bytes).toList ++ post) :
    Lex.run src (fuel + 1) pre.length acc =
      Lex.run src fuel (pre.length + (Render.stringLit bytes).length)
        (acc.push ⟨.string bytes,
          src.loc pre.length (pre.length + (Render.stringLit bytes).length)⟩) :=
  run_tok (step_stringLit bytes h) (by simp)

/-- An ASCII string decodes scalar by scalar, each at its own index as byte offset. -/
theorem decode_ascii {s : String} (ha : ascii s.toList = true) :
    ∃ d, decodeUtf8 s.toUTF8 = .ok d ∧
      (⟨d.map (·.1), d.map (·.2), s.toUTF8.size⟩ : LexSource).chars.toList = s.toList ∧
      ∀ a, a ≤ s.length →
        (⟨d.map (·.1), d.map (·.2), s.toUTF8.size⟩ : LexSource).off a = a := by
  have hb := toUTF8_ascii ha
  rw [String.ofList_toList] at hb
  have hbsize : s.toUTF8.size = s.toList.length := by
    show s.toUTF8.data.size = s.toList.length
    rw [← Array.length_toList, hb, List.length_map]
  obtain ⟨d, hd, hdl⟩ := decode_off hb ha s.toList.length 0 #[] (by simp)
  simp only [List.nil_append, List.drop_zero] at hdl
  have hdsize : d.size = s.toList.length := by rw [← Array.length_toList, hdl]; simp
  refine ⟨d, hd, by simp [hdl], fun a ha => ?_⟩
  rw [← String.length_toList] at ha
  show (d.map (·.2))[a]?.getD s.toUTF8.size = a
  rcases Nat.lt_or_ge a s.toList.length with h | h
  · rw [Array.getElem?_map, ← Array.getElem?_toList, hdl]
    simp [h]
  · have : a = s.toList.length := by omega
    subst this
    rw [Array.getElem?_eq_none (by simp [hdsize]), Option.getD_none, hbsize]

/-- **The literal alone:** `lex` of the rendered literal is its `STRING` token then `eof`, at
byte offsets (the text is ASCII, so offsets are scalar indices). -/
theorem lex_stringLit (bytes : List UInt8) :
    lex (Render.stringLit bytes).toUTF8 =
      .ok #[⟨.string bytes, ⟨0, (Render.stringLit bytes).length⟩⟩,
        ⟨.eof, ⟨(Render.stringLit bytes).length, (Render.stringLit bytes).length⟩⟩] := by
  have ha : ascii (Render.stringLit bytes).toList = true := List.all_eq_true.mpr fun c hc => by
    simpa using stringLit_ascii bytes c hc
  obtain ⟨d, hdec, hX, hoff⟩ := decode_ascii ha
  have hdsize : d.size = (Render.stringLit bytes).length := by
    rw [← String.length_toList, ← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (Render.stringLit bytes).toUTF8.size⟩ : LexSource) =
    src at hX hoff ⊢
  rw [hdsize]
  show Lex.run src ((Render.stringLit bytes).length + 1 + 1) ([] : List Char).length #[] = _
  rw [run_stringLit (pre := []) (post := []) bytes _ #[] (by simpa using hX),
    run_eof (step_eof' (by rw [← Array.length_toList, hX, String.length_toList]; simp)) rfl]
  simp only [LexSource.loc, List.length_nil, Nat.zero_add, hoff 0 (Nat.zero_le _),
    hoff _ (Nat.le_refl _)]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.StringLit
