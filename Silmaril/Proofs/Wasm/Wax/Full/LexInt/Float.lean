module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.Float.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StringLit
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # Proofs: float literal spellings in the production lexer

* `hexnum_mem`: the matches of `hexnum` on a hexadecimal run are exactly its non-empty prefixes.
* `step_nan`: `nan:0x` then a hexadecimal run, followed by a `HexStop` scalar, is one `FLOAT`
  token. The float rule's `nan:0x` alternative is the only match longer than `nan`.
* `step_inf`: `inf`, followed by a scalar that does not continue an identifier, is the keyword
  token `.inf`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.Float

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open PF PF2 PF3 PF4 PF5 PF8 PR
open Silmaril.Proofs.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

/-- The repeated part of `hexnum`: an optional `_` then a hexadecimal digit. -/
abbrev hexTail : Re := Re.seq (Re.opt (Re.lit "_")) (Re.sat isHexDigit)

theorem hexTail_digit {cs : Array Char} {j : Nat} {d : Char} (hj : cs[j]? = some d)
    (hd : isHexDigit d = true) : hexTail cs j = [j + 1] := by
  have hu : d ≠ '_' := by rintro rfl; exact absurd hd (by decide)
  have : Re.opt (Re.lit "_") cs j = [j] := by
    simp [Re.opt, Re.alt, Re.eps, lit_underscore_nil hj hu]
  simp [hexTail, Re.seq, this, sat_cons hj hd]

theorem hexTail_stop {cs : Array Char} {j : Nat} {c : Char} (hj : cs[j]? = some c)
    (hc : HexStop c) : hexTail cs j = [] := by
  have : Re.opt (Re.lit "_") cs j = [j] := by
    simp [Re.opt, Re.alt, Re.eps, lit_underscore_nil hj hc.2]
  have hs : Re.sat isHexDigit cs j = [] :=
    sat_nil (fun c' hc' => by rw [hj] at hc'; cases hc'; exact hc.1)
  simp [hexTail, Re.seq, this, hs]

section Run

variable {cs : Array Char} {pre hs post : List Char} {c : Char}

theorem hrun_digit (hhs : HexRun hs) (h : cs.toList = pre ++ hs ++ c :: post) :
    ∀ s < hs.length, ∃ d, cs[pre.length + s]? = some d ∧ isHexDigit d = true := by
  intro s hs'
  refine ⟨hs[s], ?_, hhs.2 _ (List.getElem_mem hs')⟩
  rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hs']
  simp

theorem hexnum_mem (hhs : HexRun hs) (hc : HexStop c) (h : cs.toList = pre ++ hs ++ c :: post)
    (x : Nat) :
    x ∈ hexnum cs pre.length ↔ pre.length + 1 ≤ x ∧ x ≤ pre.length + hs.length := by
  have hk : 0 < hs.length := List.length_pos_iff.mpr hhs.1
  have hrun := hrun_digit hhs h
  have hlt := run_lt h
  obtain ⟨d, hd, hdig⟩ := hrun 0 hk
  rw [Nat.add_zero] at hd
  unfold hexnum
  rw [mem_seq, sat_cons hd hdig]
  simp only [List.mem_singleton, exists_eq_left]
  unfold Re.star
  rw [loop_mem (hs.length - 1) (cs.size + 1) [pre.length + 1] (pre.length + 1)
    (fun s hs' => by
      obtain ⟨d, hd, hdig⟩ := hrun (s + 1) (by omega)
      rw [show pre.length + 1 + s = pre.length + (s + 1) by omega]
      exact hexTail_digit hd hdig)
    (by
      rw [show pre.length + 1 + (hs.length - 1) = pre.length + hs.length by omega]
      exact hexTail_stop (run_stop h) hc)
    (by omega) (fun y hy => by simp at hy; omega) x]
  simp only [List.mem_singleton]
  omega

end Run

/-! ## Shared facts at a first scalar -/

theorem num_nil_at {cs : Array Char} {i : Nat} {c0 : Char} (h0 : cs[i]? = some c0)
    (hd : isDigit c0 = false) : num cs i = [] :=
  seq_nil (sat_nil (fun c hc => by rw [h0] at hc; cases hc; exact hd))

theorem decfloat_nil_at {cs : Array Char} {i : Nat} {c0 : Char} (h0 : cs[i]? = some c0)
    (hd : isDigit c0 = false) : decfloat cs i = [] := by
  unfold decfloat
  exact alt_nil (seq_nil (num_nil_at h0 hd)) (seq_nil (num_nil_at h0 hd))

theorem lit_cons_eq {cs : Array Char} {pre w post : List Char} {s : String}
    (hs : s.toList = w) (h : cs.toList = pre ++ w ++ post) :
    Re.lit s cs pre.length = [pre.length + w.length] := by
  rw [lit_eq, ite_eq_left_of_eq_true _ _ (eq_true ?_), hs]
  rw [List.all_eq_true]
  intro k hk
  have hk' : k < w.length := by simpa [hs] using hk
  have : cs[pre.length + k]? = w[k]? := by
    rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hk']
  simp [this, hs]

/-! ## `nan:0x` then a hexadecimal run -/

section Nan

variable {cs : Array Char} {pre hs post : List Char} {c : Char}

theorem float_mem_nan (hhs : HexRun hs) (hc : HexStop c)
    (h : cs.toList = pre ++ ("nan:0x".toList ++ hs) ++ c :: post) (x : Nat) :
    x ∈ Lex.float cs pre.length ↔
      pre.length + 7 ≤ x ∧ x ≤ pre.length + 6 + hs.length := by
  have h0 : cs[pre.length]? = some 'n' := by
    rw [getElem?_arr, h]; simp
  have hlit := lit_cons_eq (s := "nan:0x") (pre := pre) (w := "nan:0x".toList)
    (post := hs ++ c :: post) rfl (by rw [h]; simp)
  have h' : cs.toList = (pre ++ "nan:0x".toList) ++ hs ++ c :: post := by rw [h]; simp
  have hlen : (pre ++ "nan:0x".toList).length = pre.length + 6 := by simp
  have h0x : Re.lit "0x" cs pre.length = [] :=
    lit_nil_of_ne (k := 0) (by decide) (by rw [Nat.add_zero, h0]; decide)
  unfold Lex.float
  rw [mem_alt, decfloat_nil_at h0 (by decide), mem_alt]
  unfold hexfloat
  rw [alt_nil (seq_nil h0x) (seq_nil h0x), mem_seq, hlit]
  simp only [List.not_mem_nil, false_or, List.mem_singleton, exists_eq_left]
  rw [show pre.length + "nan:0x".toList.length = (pre ++ "nan:0x".toList).length by simp,
    hexnum_mem hhs hc h' x, hlen]

theorem fixed_nan_bound (h : cs.toList = pre ++ ['n', 'a', 'n'] ++ ':' :: post)
    {s : String} {t : Token} (hmem : (s, t) ∈ fixedTokens) {m : Nat}
    (hm : ruleMatch cs pre.length (.fixed s t) = some m) : m ≤ 3 :=
  (fixed_bound h (by decide) hmem hm).1

/-- **`nan:0x` and a payload** is one `FLOAT` token. -/
theorem best_nan (hhs : HexRun hs) (hc : HexStop c)
    (h : cs.toList = pre ++ ("nan:0x".toList ++ hs) ++ c :: post) :
    best cs pre.length = some (.float, 6 + hs.length) := by
  have hk : 1 ≤ hs.length := List.length_pos_iff.mpr hhs.1
  have h3 : cs.toList = pre ++ ['n', 'a', 'n'] ++ ':' :: ("0x".toList ++ hs ++ c :: post) := by
    rw [h]; simp
  have h0 : cs[pre.length]? = some 'n' := at_first (rest := ['a', 'n']) h3
  have h1 : cs[pre.length + 1]? = some 'a' := by simpa using at_second (rest := ['a', 'n']) h3
  have hst : Start cs pre.length 'n' :=
    ⟨h0, by decide, by decide, by decide, fun e => absurd e (by decide),
      by rw [h1]; decide, fun e => absurd e (by decide)⟩
  have hf : ruleMatch cs pre.length .float = some (6 + hs.length) := by
    simp only [ruleMatch]
    exact longest_eq ((float_mem_nan hhs hc h _).mpr ⟨by omega, by omega⟩)
      (fun j hj => by have := ((float_mem_nan hhs hc h j).mp hj).2; omega)
  apply best_of_split (pre := [.white, .newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int])
    (post := [.ident, .string, .charPlain, .charEscape, .charUnicode, .charHex, .eof, .complX,
      .any]) (by rw [rules_eq]; simp) hf
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s', t'⟩, hmem', rfl⟩) | rfl
    · rw [white_none hst] at hm; cases hm
    · rw [newline_none hst] at hm; cases hm
    · rw [lineComment_none hst] at hm; cases hm
    · rw [blockComment_none hst] at hm; cases hm
    · have := fixed_nan_bound h3 hmem' hm; omega
    · rw [int_none hst] at hm; cases hm
  · intro r hr m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ident_run h3 (by decide) (by decide) (by decide)] at hm; cases hm; simp; omega
    · rw [string_none hst] at hm; cases hm
    · rw [charPlain_none hst] at hm; cases hm
    · rw [charEscape_none hst] at hm; cases hm
    · rw [charUnicode_none hst] at hm; cases hm
    · rw [charHex_none hst] at hm; cases hm
    · rw [eof_none hst] at hm; cases hm
    · have := complX_le hm; omega
    · have := any_le hm; omega

end Nan

theorem step_nan {src : LexSource} {pre hs post : List Char} {c : Char} (hhs : HexRun hs)
    (hc : HexStop c) (h : src.chars.toList = pre ++ ("nan:0x".toList ++ hs) ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.float (String.ofList ("nan:0x".toList ++ hs)),
        src.loc pre.length (pre.length + (6 + hs.length))⟩, pre.length + (6 + hs.length)) := by
  have hb := best_nan hhs hc h
  have hext := extract_of_list (post := c :: post) h
  have hl : ("nan:0x".toList ++ hs).length = 6 + hs.length := by simp; omega
  rw [hl] at hext
  simp only [Lex.step, hb, LexSource.text, hext]

/-! ## `inf` -/

theorem no_longer_inf :
    fixedTokens.all (fun p => decide (p.1.toList.length ≤ 3) ||
      !(p.1.toList.take 3 == ['i', 'n', 'f'])) = true := by decide

theorem noLonger_inf (c : Char) : NoLonger ['i', 'n', 'f'] c = true := by
  unfold NoLonger
  rw [List.all_eq_true]
  intro p hp
  have h := List.all_eq_true.mp no_longer_inf p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h ⊢
  rcases h with h | h
  · exact .inl h
  · right
    cases hpre : (['i', 'n', 'f'] ++ [c]).isPrefixOf p.1.toList with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hpre
      rw [← hu] at h
      simp at h

/-- **`inf`**, followed by a scalar that does not continue an identifier, is the keyword token. -/
theorem step_inf {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ ['i', 'n', 'f'] ++ c :: post) (hc : idCont c = false) :
    Lex.step src pre.length =
      .ok (some ⟨.inf, src.loc pre.length (pre.length + 3)⟩, pre.length + 3) :=
  step_fixed (s := "inf") (t := .inf) (c0 := 'i') (rest := ['n', 'f']) (by decide) (by decide) h
    (by decide) (by simp) (noLonger_inf c) (by simp [IdentShort, hc]; decide)

/-! ## Finite hexadecimal floats -/

theorem at_split {cs : Array Char} {A B : List Char} {x : Char} (h : cs.toList = A ++ x :: B) :
    cs[A.length]? = some x := by
  rw [getElem?_arr, h]; simp

theorem at_mid {cs : Array Char} {A M B : List Char} (h : cs.toList = A ++ M ++ B) {z : Nat}
    (h1 : A.length ≤ z) (h2 : z < A.length + M.length) : ∃ ch ∈ M, cs[z]? = some ch := by
  refine ⟨M[z - A.length], List.getElem_mem (by omega), ?_⟩
  rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  simp

theorem longest_le {r : Re} {cs : Array Char} {i k m : Nat} (hm : Re.longest r cs i = some m)
    (hle : ∀ j ∈ r cs i, j ≤ i + k) : m ≤ k :=
  longest_fold_le (i := i) (k := k) (r cs i) none (fun j hj => by have := hle j hj; omega)
    (fun _ h => by cases h) m hm

theorem mem_sat {p : Char → Bool} {cs : Array Char} {j x : Nat} (hx : x ∈ Re.sat p cs j) :
    x = j + 1 ∧ ∃ ch, cs[j]? = some ch ∧ p ch = true := by
  unfold Re.sat at hx
  split at hx
  · rename_i hj
    split at hx
    · rename_i hp
      simp at hx
      exact ⟨hx, _, by simp [hj], hp⟩
    · simp at hx
  · simp at hx

theorem mem_lit_dot {cs : Array Char} {j x : Nat} (hx : x ∈ Re.lit "." cs j) :
    x = j + 1 ∧ cs[j]? = some '.' := by
  by_cases hl : Re.lit "." cs j = []
  · rw [hl] at hx; simp at hx
  · obtain ⟨hk, he⟩ := lit_ne_nil hl
    rw [he] at hx
    simp at hx
    exact ⟨by simpa using hx, by simpa using hk 0 (by decide)⟩

section Hex

variable {cs : Array Char} {pre H F E post : List Char} {sg c : Char}

theorem hf_not_p (hs : HexShape H F E sg) :
    ∀ ch ∈ H ++ F, (ch == 'p' || ch == 'P') = false := by
  intro ch hch
  have hhex : isHexDigit ch = true ∨ ch = '.' := by
    rcases List.mem_append.mp hch with hch | hch
    · exact .inl (hs.head.2 ch hch)
    · rcases hs.frac with rfl | ⟨fr, rfl, hfr⟩
      · simp at hch
      · rcases List.mem_cons.mp hch with rfl | hch
        · exact .inr rfl
        · exact .inl (hfr.2 ch hch)
  rcases hhex with hd | rfl
  · cases hp : (ch == 'p' || ch == 'P')
    · rfl
    · simp only [Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with rfl | rfl <;> exact absurd hd (by decide)
  · decide

theorem num_mem_x (h0 : cs[pre.length]? = some '0') (h1 : cs[pre.length + 1]? = some 'x')
    (x : Nat) : x ∈ num cs pre.length ↔ x = pre.length + 1 := by
  unfold num
  rw [mem_seq, sat_cons h0 (by decide)]
  simp only [List.mem_singleton, exists_eq_left]
  unfold Re.star
  have hstop : numTail cs (pre.length + 1 + 0) = [] := by
    have : Re.opt (Re.lit "_") cs (pre.length + 1) = [pre.length + 1] := by
      simp [Re.opt, Re.alt, Re.eps, lit_underscore_nil h1 (by decide)]
    have hs : Re.sat isDigit cs (pre.length + 1) = [] :=
      sat_nil (fun c' hc' => by rw [h1] at hc'; cases hc'; decide)
    simp [numTail, Re.seq, this, hs]
  rw [loop_mem 0 (cs.size + 1) [pre.length + 1] (pre.length + 1) (fun s hs => by omega) hstop
    (by omega) (fun y hy => by simp at hy; omega) x]
  simp only [List.mem_singleton]
  omega

theorem decfloat_nil_x (h0 : cs[pre.length]? = some '0') (h1 : cs[pre.length + 1]? = some 'x') :
    decfloat cs pre.length = [] := by
  have hdot : Re.lit "." cs (pre.length + 1) = [] :=
    lit_nil_of_ne (k := 0) (by decide) (by rw [Nat.add_zero, h1]; decide)
  unfold decfloat
  apply alt_nil
  · apply seq_nil_of
    intro y hy
    rw [(num_mem_x h0 h1 y).mp hy]
    apply seq_nil_of
    intro z hz
    rcases mem_opt.mp hz with rfl | hz
    · exact seq_nil (sat_nil fun c' hc' => by rw [h1] at hc'; cases hc'; decide)
    · rw [seq_nil hdot] at hz; exact absurd hz (List.not_mem_nil)
  · apply seq_nil_of
    intro y hy
    rw [(num_mem_x h0 h1 y).mp hy]
    exact seq_nil hdot

variable (hs : HexShape H F E sg) (hc : NumStop c)
  (h : cs.toList = pre ++ hexText H F E sg ++ c :: post)
include hs hc h

theorem sign_num_mem (x : Nat) :
    x ∈ Re.seq sign num cs (pre.length + 2 + H.length + F.length + 1) →
      x ≤ pre.length + 2 + H.length + F.length + 2 + E.length := by
  intro hx
  have hsg : cs[pre.length + 2 + H.length + F.length + 1]? = some sg := by
    have := at_split (A := pre ++ '0' :: 'x' :: (H ++ F ++ ['p'])) (x := sg)
      (B := E ++ c :: post) (by rw [h]; simp)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hE' : cs.toList = (pre ++ '0' :: 'x' :: (H ++ F ++ ['p', sg])) ++ E ++ c :: post := by
    rw [h]; simp
  obtain ⟨w, hw, hx⟩ := mem_seq.mp hx
  rcases mem_opt.mp hw with rfl | hw
  · have hnd : isDigit sg = false := by rcases hs.sign with rfl | rfl <;> decide
    rw [num_nil_at hsg hnd] at hx; simp at hx
  · obtain ⟨rfl, -⟩ := mem_sat hw
    have := (num_mem_num hs.exp hc hE' x).mp
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx)
    simp at this; omega

theorem sign_num_end :
    pre.length + 2 + H.length + F.length + 2 + E.length ∈
      Re.seq sign num cs (pre.length + 2 + H.length + F.length + 1) := by
  have hsg : cs[pre.length + 2 + H.length + F.length + 1]? = some sg := by
    have := at_split (A := pre ++ '0' :: 'x' :: (H ++ F ++ ['p'])) (x := sg)
      (B := E ++ c :: post) (by rw [h]; simp)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hE' : cs.toList = (pre ++ '0' :: 'x' :: (H ++ F ++ ['p', sg])) ++ E ++ c :: post := by
    rw [h]; simp
  have hk := List.length_pos_iff.mpr hs.exp.1
  refine mem_seq.mpr ⟨pre.length + 2 + H.length + F.length + 2, mem_opt.mpr (.inr ?_), ?_⟩
  · rw [sat_cons hsg (by rcases hs.sign with rfl | rfl <;> decide)]
    simp
  · have := (num_mem_num hs.exp hc hE' (pre.length + 2 + H.length + F.length + 2 + E.length)).mpr
      (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

omit hc in
theorem hexnum_H (y : Nat) : y ∈ hexnum cs (pre.length + 2) ↔
    pre.length + 3 ≤ y ∧ y ≤ pre.length + 2 + H.length := by
  rcases hs.frac with rfl | ⟨fr, rfl, -⟩
  · have h' : cs.toList = (pre ++ ['0', 'x']) ++ H ++ 'p' :: (sg :: E ++ c :: post) := by
      rw [h]; simp
    have := hexnum_mem hs.head (by decide) h' y
    simp at this; omega
  · have h' :
        cs.toList = (pre ++ ['0', 'x']) ++ H ++ '.' :: (fr ++ 'p' :: sg :: E ++ c :: post) := by
      rw [h]; simp
    have := hexnum_mem hs.head (by decide) h' y
    simp at this; omega

omit hc in
/-- Below `b` (the `p`), the scalars are digits of `H`, the `.` or digits of the fraction. -/
theorem not_p_below (z : Nat) (h1 : pre.length + 2 ≤ z)
    (h2 : z < pre.length + 2 + H.length + F.length) {ch : Char} (hz : cs[z]? = some ch) :
    (ch == 'p' || ch == 'P') = false := by
  obtain ⟨ch', hmem, hz'⟩ := at_mid (A := pre ++ ['0', 'x']) (M := H ++ F)
    (B := 'p' :: sg :: E ++ c :: post) (by rw [h]; simp) (z := z) (by simp; omega)
    (by simp; omega)
  rw [hz] at hz'
  injection hz' with e
  subst e
  exact hf_not_p hs _ hmem

omit hc in
/-- After `H`, the optional `.` and fraction end at or before `b`. -/
theorem opt_frac_le (y z : Nat) (hy : pre.length + 3 ≤ y ∧ y ≤ pre.length + 2 + H.length)
    (hz : z ∈ Re.opt (Re.seq (Re.lit ".") (Re.opt hexnum)) cs y) :
    pre.length + 3 ≤ z ∧ z ≤ pre.length + 2 + H.length + F.length := by
  rcases mem_opt.mp hz with rfl | hz
  · omega
  · obtain ⟨w, hw, hz⟩ := mem_seq.mp hz
    obtain ⟨rfl, hdot⟩ := mem_lit_dot hw
    by_cases hya : y < pre.length + 2 + H.length
    · obtain ⟨ch, hmem, hch⟩ := at_mid (A := pre ++ ['0', 'x']) (M := H)
        (B := F ++ 'p' :: sg :: E ++ c :: post) (by rw [h]; simp) (z := y) (by simp; omega)
        (by simp; omega)
      rw [hdot] at hch; cases hch
      exact absurd (hs.head.2 _ hmem) (by decide)
    · have hya : y = pre.length + 2 + H.length := by omega
      subst hya
      rcases hs.frac with rfl | ⟨fr, rfl, hfr⟩
      · have := at_split (A := pre ++ '0' :: 'x' :: H) (x := 'p') (B := sg :: E ++ c :: post)
          (by rw [h]; simp)
        rw [show (pre ++ '0' :: 'x' :: H).length = pre.length + 2 + H.length by simp; omega,
          hdot] at this
        cases this
      · have h' : cs.toList = (pre ++ '0' :: 'x' :: (H ++ ['.'])) ++ fr ++ 'p' ::
            (sg :: E ++ c :: post) := by rw [h]; simp
        rcases mem_opt.mp hz with rfl | hz
        · simp
        · have := (hexnum_mem hfr (by decide) h' z).mp
            (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz)
          simp at this; simp; omega

theorem alt1_tail_le (y : Nat) (hy : pre.length + 3 ≤ y ∧ y ≤ pre.length + 2 + H.length)
    (x : Nat) (hx : x ∈ Re.seq (Re.opt (Re.seq (Re.lit ".") (Re.opt hexnum)))
      (Re.seq (Re.sat (fun c => c == 'p' || c == 'P')) (Re.seq sign num)) cs y) :
    x ≤ pre.length + 2 + H.length + F.length + 2 + E.length := by
  obtain ⟨z, hz, hx⟩ := mem_seq.mp hx
  have hzb := opt_frac_le hs h y z hy hz
  obtain ⟨w, hw, hx⟩ := mem_seq.mp hx
  obtain ⟨rfl, ch, hch, hp⟩ := mem_sat hw
  have hzb' : z = pre.length + 2 + H.length + F.length := by
    by_contra hne
    have := not_p_below hs h z (by omega) (by omega) hch
    rw [hp] at this; cases this
  subst hzb'
  exact sign_num_mem hs hc h x hx

omit hc in
theorem alt2_tail_le (y : Nat) (hy : pre.length + 3 ≤ y ∧ y ≤ pre.length + 2 + H.length)
    (x : Nat) (hx : x ∈ Re.seq (Re.lit ".") (Re.opt hexnum) cs y) :
    x ≤ pre.length + 2 + H.length + F.length := by
  have := opt_frac_le hs h y x hy (mem_opt.mpr (.inr hx))
  omega

/-- **The float rule on a hexadecimal float** matches up to the end of the exponent, and no
further. -/
theorem float_le (x : Nat) (hx : x ∈ Lex.float cs pre.length) :
    x ≤ pre.length + 2 + H.length + F.length + 2 + E.length := by
  have h0 : cs[pre.length]? = some '0' := by
    have := at_split (A := pre) (x := '0') (B := 'x' :: (H ++ F ++ 'p' :: sg :: E) ++ c :: post)
      (by rw [h]; simp)
    exact this
  have h1 : cs[pre.length + 1]? = some 'x' := by
    have := at_split (A := pre ++ ['0']) (x := 'x') (B := (H ++ F ++ 'p' :: sg :: E) ++ c :: post)
      (by rw [h]; simp)
    simpa using this
  have hlit := lit_cons_eq (s := "0x") (pre := pre) (w := ['0', 'x'])
    (post := (H ++ F ++ 'p' :: sg :: E) ++ c :: post) rfl (by rw [h]; simp)
  have hnan : Re.lit "nan:0x" cs pre.length = [] :=
    lit_nil_of_ne (k := 0) (by decide) (by rw [Nat.add_zero, h0]; decide)
  unfold Lex.float at hx
  rw [mem_alt, decfloat_nil_x h0 h1, mem_alt, seq_nil hnan] at hx
  simp only [List.not_mem_nil, false_or, or_false] at hx
  unfold hexfloat at hx
  rw [mem_alt] at hx
  rcases hx with hx | hx
  · obtain ⟨y, hy, hx⟩ := mem_seq.mp hx
    rw [hlit] at hy; simp at hy; subst hy
    obtain ⟨y2, hy2, hx⟩ := mem_seq.mp hx
    exact alt1_tail_le hs hc h y2 ((hexnum_H hs h y2).mp hy2) x hx
  · obtain ⟨y, hy, hx⟩ := mem_seq.mp hx
    rw [hlit] at hy; simp at hy; subst hy
    obtain ⟨y2, hy2, hx⟩ := mem_seq.mp hx
    have := alt2_tail_le hs h y2 ((hexnum_H hs h y2).mp hy2) x hx
    omega

theorem float_end :
    pre.length + 2 + H.length + F.length + 2 + E.length ∈ Lex.float cs pre.length := by
  have hlit := lit_cons_eq (s := "0x") (pre := pre) (w := ['0', 'x'])
    (post := (H ++ F ++ 'p' :: sg :: E) ++ c :: post) rfl (by rw [h]; simp)
  have hk := List.length_pos_iff.mpr hs.head.1
  have hp : cs[pre.length + 2 + H.length + F.length]? = some 'p' := by
    have := at_split (A := pre ++ '0' :: 'x' :: (H ++ F)) (x := 'p') (B := sg :: E ++ c :: post)
      (by rw [h]; simp)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hz : pre.length + 2 + H.length + F.length ∈
      Re.opt (Re.seq (Re.lit ".") (Re.opt hexnum)) cs (pre.length + 2 + H.length) := by
    rcases hs.frac with rfl | ⟨fr, rfl, hfr⟩
    · exact mem_opt.mpr (.inl (by simp))
    · have hfk := List.length_pos_iff.mpr hfr.1
      have hdot := lit_cons_eq (s := ".") (pre := pre ++ '0' :: 'x' :: H) (w := ['.'])
        (post := fr ++ 'p' :: sg :: E ++ c :: post) rfl (by rw [h]; simp)
      have h' : cs.toList = (pre ++ '0' :: 'x' :: (H ++ ['.'])) ++ fr ++ 'p' ::
          (sg :: E ++ c :: post) := by rw [h]; simp
      refine mem_opt.mpr (.inr (mem_seq.mpr ⟨pre.length + 2 + H.length + 1, ?_, ?_⟩))
      · rw [show pre.length + 2 + H.length = (pre ++ '0' :: 'x' :: H).length by simp; omega,
          hdot]
        simp
      · refine mem_opt.mpr (.inr ?_)
        have := (hexnum_mem hfr (by decide) h' (pre.length + 2 + H.length + (fr.length + 1))).mpr
          (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  unfold Lex.float
  refine mem_alt.mpr (.inr (mem_alt.mpr (.inl ?_)))
  unfold hexfloat
  refine mem_alt.mpr (.inl (mem_seq.mpr ⟨pre.length + 2, by rw [hlit]; simp, ?_⟩))
  refine mem_seq.mpr ⟨pre.length + 2 + H.length,
    (hexnum_H hs h _).mpr ⟨by omega, Nat.le_refl _⟩,
    mem_seq.mpr ⟨_, hz, mem_seq.mpr ⟨_, ?_, sign_num_end hs hc h⟩⟩⟩
  rw [sat_cons hp (by decide)]
  simp

theorem float_match :
    ruleMatch cs pre.length .float = some (2 + H.length + F.length + 2 + E.length) := by
  simp only [ruleMatch]
  exact longest_eq (by simpa [Nat.add_assoc] using float_end hs hc h)
    (fun j hj => by have := float_le hs hc h j hj; omega)

/-- **A finite hexadecimal float** is one `FLOAT` token. -/
theorem best_hex :
    best cs pre.length = some (.float, 2 + H.length + F.length + 2 + E.length) := by
  have h0 : cs[pre.length]? = some '0' := at_split (A := pre) (x := '0')
    (B := 'x' :: (H ++ F ++ 'p' :: sg :: E) ++ c :: post) (by rw [h]; simp)
  have hlit := lit_cons_eq (s := "0x") (pre := pre) (w := ['0', 'x'])
    (post := (H ++ F ++ 'p' :: sg :: E) ++ c :: post) rfl (by rw [h]; simp)
  have h1 : cs[pre.length + 1]? = some 'x' := by
    have := at_split (A := pre ++ ['0']) (x := 'x') (B := (H ++ F ++ 'p' :: sg :: E) ++ c :: post)
      (by rw [h]; simp)
    simpa using this
  have hk := List.length_pos_iff.mpr hs.exp.1
  have hint : ∀ m, ruleMatch cs pre.length .int = some m → m < 2 + H.length + F.length + 2 +
      E.length := by
    intro m hm
    simp only [ruleMatch] at hm
    have := longest_le (k := 2 + H.length) hm (fun j hj => by
      unfold Lex.int at hj
      rcases mem_alt.mp hj with hj | hj
      · rw [(num_mem_x h0 h1 j).mp hj]; omega
      · obtain ⟨y, hy, hj⟩ := mem_seq.mp hj
        rw [hlit] at hy; simp at hy; subst hy
        have := ((hexnum_H hs h j).mp hj).2; omega)
    omega
  apply best_of_split (pre := [.white, .newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int])
    (post := [.ident, .string, .charPlain, .charEscape, .charUnicode, .charHex, .eof, .complX,
      .any]) (by rw [rules_eq]; simp) (float_match hs hc h)
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s', t'⟩, hmem', rfl⟩) | rfl
    · rw [white_none' h0 (by decide) (by decide)] at hm; cases hm
    · rw [newline_none' h0 (by decide) (by decide)] at hm; cases hm
    · rw [lineComment_none' h0 (by decide)] at hm; cases hm
    · rw [blockComment_none' h0 (by decide)] at hm; cases hm
    · simp only [fx, ruleMatch, fixed_nil_at_digit h0 (by decide) hmem'] at hm; cases hm
    · exact hint m hm
  · intro r hr m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ident_none' h0 (by decide) (by decide)] at hm; cases hm
    · rw [string_none' h0 (by decide)] at hm; cases hm
    · rw [charPlain_none' h0 (by decide)] at hm; cases hm
    · rw [charEscape_none' h0 (by decide)] at hm; cases hm
    · rw [charUnicode_none' h0 (by decide)] at hm; cases hm
    · rw [charHex_none' h0 (by decide)] at hm; cases hm
    · rw [eof_none' h0] at hm; cases hm
    · have := complX_le hm; omega
    · have := any_le hm; omega

end Hex

/-- The hex step before any scalar that ends the exponent's digit run (`NumStop`), such as `.`. -/
theorem step_hex_num {src : LexSource} {pre H F E post : List Char} {sg c : Char}
    (hs : HexShape H F E sg) (hc : NumStop c)
    (h : src.chars.toList = pre ++ hexText H F E sg ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.float (String.ofList (hexText H F E sg)),
        src.loc pre.length (pre.length + (hexText H F E sg).length)⟩,
        pre.length + (hexText H F E sg).length) := by
  have hb := best_hex hs hc h
  have hext := extract_of_list (post := c :: post) h
  have hl : (hexText H F E sg).length = 2 + H.length + F.length + 2 + E.length := by
    simp; omega
  rw [hl] at hext ⊢
  simp only [Lex.step, hb, LexSource.text, hext]

theorem step_hex {src : LexSource} {pre H F E post : List Char} {sg c : Char}
    (hs : HexShape H F E sg) (hc : IntStop c)
    (h : src.chars.toList = pre ++ hexText H F E sg ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.float (String.ofList (hexText H F E sg)),
        src.loc pre.length (pre.length + (hexText H F E sg).length)⟩,
        pre.length + (hexText H F E sg).length) :=
  step_hex_num hs (IntStop.numStop hc) h

/-! ## The magnitudes `Convert.floatMagnitude` emits -/

@[simp] theorem toString_str (s : String) : toString s = s := rfl

theorem mem_toDigits16 : ∀ (n : Nat) {c : Char}, c ∈ Nat.toDigits 16 n → isHexDigit c = true
  | n, c, hc => by
    rw [Nat.toDigits_eq_ite (by decide)] at hc
    split at hc
    · rename_i hn
      simp only [List.mem_singleton] at hc
      subst hc
      exact (StringLit.digit_facts n hn).1
    · rename_i hn
      rcases List.mem_append.mp hc with hc | hc
      · exact mem_toDigits16 (n / 16) hc
      · simp only [List.mem_singleton] at hc
        subst hc
        exact (StringLit.digit_facts (n % 16) (Nat.mod_lt _ (by decide))).1
  decreasing_by omega

theorem hexRun_toDigits (n : Nat) : HexRun (Nat.toDigits 16 n) :=
  ⟨Nat.toDigits_ne_nil, fun _ hc => mem_toDigits16 n hc⟩

theorem hexRun_hexDigits (w n : Nat) : HexRun (Decompile.Convert.hexDigits w n).toList := by
  unfold Decompile.Convert.hexDigits
  simp only [String.toList_append, String.toList_ofList]
  refine ⟨by simp [Nat.toDigits_ne_nil], fun d hd => ?_⟩
  rcases List.mem_append.mp hd with hd | hd
  · rw [(List.mem_replicate.mp hd).2]; decide
  · exact mem_toDigits16 n hd

theorem pexp_shape (k : Int) : ∃ sg E, (if k < 0 then toString "p" ++ toString k
    else toString "p+" ++ toString k).toList = 'p' :: sg :: E ∧ (sg = '+' ∨ sg = '-') ∧
      DecRun E := by
  cases k with
  | ofNat n =>
    refine ⟨'+', (toString n).toList, ?_, .inl rfl, decRun_toString n⟩
    have : ¬ (Int.ofNat n < 0) := by simp
    simp only [this, ↓reduceIte, String.toList_append]
    simp [Int.toString_eq_repr, Int.repr_eq_ite]
  | negSucc n =>
    refine ⟨'-', (toString (n + 1)).toList, ?_, .inr rfl, decRun_toString (n + 1)⟩
    simp only [show Int.negSucc n < 0 from Int.negSucc_lt_zero n, ↓reduceIte,
      String.toList_append]
    simp [Int.toString_eq_repr, Int.repr_eq_ite]

/-- **The emitted magnitudes**: `inf`, `nan:0x` and a hexadecimal payload, or a finite
hexadecimal float of `HexShape`. -/
theorem floatMagnitude_shape (e m bits : Nat) :
    let mag := Decompile.Convert.floatMagnitude e m bits
    mag = "inf" ∨ (∃ hs, HexRun hs ∧ mag.toList = "nan:0x".toList ++ hs) ∨
      ∃ H F E sg, HexShape H F E sg ∧ mag.toList = hexText H F E sg := by
  intro mag
  unfold mag Decompile.Convert.floatMagnitude
  simp only []
  split
  · split
    · exact .inl rfl
    · refine .inr (.inl ⟨Nat.toDigits 16 (bits % 2 ^ m), hexRun_toDigits _, ?_⟩)
      simp
  · split
    · split
      · refine .inr (.inr ⟨['0'], [], ['0'], '+',
          ⟨⟨by simp, (by decide)⟩, .inl rfl, .inl rfl,
          ⟨by simp, (by decide)⟩⟩, ?_⟩)
        rfl
      · obtain ⟨sg, E, hp, hsg, hE⟩ := pexp_shape (1 - (2 ^ (e - 1) - 1))
        refine .inr (.inr ⟨['0'], '.' :: (Decompile.Convert.hexDigits ((m + 3) / 4)
          (bits % 2 ^ m * 2 ^ (4 * ((m + 3) / 4) - m))).toList, E, sg,
          ⟨⟨by simp, (by decide)⟩, .inr ⟨_, rfl, hexRun_hexDigits _ _⟩, hsg, hE⟩, ?_⟩)
        simp at hp ⊢
        simp [hp]
    · obtain ⟨sg, E, hp, hsg, hE⟩ :=
        pexp_shape ((bits / 2 ^ m % 2 ^ e : Nat) - (2 ^ (e - 1) - 1))
      refine .inr (.inr ⟨['1'], '.' :: (Decompile.Convert.hexDigits ((m + 3) / 4)
        (bits % 2 ^ m * 2 ^ (4 * ((m + 3) / 4) - m))).toList, E, sg,
        ⟨⟨by simp, (by decide)⟩, .inr ⟨_, rfl, hexRun_hexDigits _ _⟩, hsg, hE⟩, ?_⟩)
      simp at hp ⊢
      simp [hp]

/-! ## One emitted magnitude -/

theorem floatStop_intStop {c : Char} (hc : FloatStop c) : IntStop c := hc.1

/-- **An emitted float magnitude**, followed by a `FloatStop` scalar, is one token of kind
`floatMagTok`, spanning the magnitude. -/
theorem step_floatMag (e m bits : Nat) {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ (Decompile.Convert.floatMagnitude e m bits).toList ++
      c :: post) (hc : FloatStop c) :
    Lex.step src pre.length =
      .ok (some ⟨floatMagTok (Decompile.Convert.floatMagnitude e m bits),
        src.loc pre.length (pre.length + (Decompile.Convert.floatMagnitude e m bits).length)⟩,
        pre.length + (Decompile.Convert.floatMagnitude e m bits).length) := by
  generalize hmag : Decompile.Convert.floatMagnitude e m bits = mag at h ⊢
  have hshape := floatMagnitude_shape e m bits
  simp only [hmag] at hshape
  rcases hshape with rfl | ⟨hs, hhs, hm⟩ | ⟨H, F, E, sg, hsh, hm⟩
  · have := step_inf (src := src) (pre := pre) (post := post) (c := c) (by simpa using h) hc.2.2
    have hl : "inf".length = 3 := by decide
    simpa [floatMagTok, hl] using this
  · have hne : mag ≠ "inf" := by
      rintro rfl; simp at hm
    rw [hm] at h
    have := step_nan hhs hc.2.1 h
    have hl : mag.length = 6 + hs.length := by
      rw [← String.length_toList, hm]; simp; omega
    have hs' : String.ofList ("nan:0x".toList ++ hs) = mag := by
      rw [← hm, String.ofList_toList]
    rw [hs', ← hl] at this
    simpa [floatMagTok, hne] using this
  · have hne : mag ≠ "inf" := by
      rintro rfl; simp [hexText] at hm
    rw [hm] at h
    have := step_hex hsh hc.1 h
    have hl : mag.length = (hexText H F E sg).length := by
      rw [← String.length_toList, hm]
    have hs' : String.ofList (hexText H F E sg) = mag := by
      rw [← hm, String.ofList_toList]
    rw [hs', ← hl] at this
    simpa [floatMagTok, hne] using this

theorem floatMag_head (e m bits : Nat) : ∃ d r,
    (Decompile.Convert.floatMagnitude e m bits).toList = d :: r ∧
      (d = 'i' ∨ d = 'n' ∨ d = '0') := by
  rcases floatMagnitude_shape e m bits with hm | ⟨hs, -, hm⟩ | ⟨H, F, E, sg, -, hm⟩
  · rw [hm]; exact ⟨'i', _, rfl, .inl rfl⟩
  · rw [hm]; exact ⟨'n', _, rfl, .inr (.inl rfl)⟩
  · rw [hm]; exact ⟨'0', _, rfl, .inr (.inr rfl)⟩

/-- **A signed emitted magnitude**: an optional `-` then the magnitude, before a `FloatStop`
scalar. -/
theorem seg_floatLit (neg : Bool) (e m bits : Nat) {src : LexSource} {pre post : List Char}
    {c : Char}
    (h : src.chars.toList = pre ++ ((if neg then ['-'] else []) ++
      (Decompile.Convert.floatMagnitude e m bits).toList) ++ c :: post) (hc : FloatStop c) :
    RunSeg src pre.length (pre.length + ((if neg then ['-'] else []) ++
      (Decompile.Convert.floatMagnitude e m bits).toList).length) (if neg then 2 else 1)
      ((if neg then [.minus] else []) ++
        [floatMagTok (Decompile.Convert.floatMagnitude e m bits)]) := by
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h ⊢
    have := step_floatMag e m bits h hc
    obtain ⟨d, r, hd, -⟩ := floatMag_head e m bits
    exact Silmaril.Wasm.Wax.Full.LexInt.RunSeg.tok (by simpa using this)
      (by rw [← String.length_toList, hd]; simp) (by simp [floatMagTok]; split <;> simp)
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨d, r, hd, hdv⟩ := floatMag_head e m bits
    have s1 : Lex.step src pre.length =
        .ok (some ⟨.minus, src.loc pre.length (pre.length + 1)⟩, pre.length + 1) := by
      have := step_fixed (src := src) (pre := pre) (post := r ++ c :: post) (s := "-")
        (t := .minus) (c0 := '-') (rest := []) (c := d) (by decide) (by decide)
        (by rw [h, hd]; simp) (by decide)
        (by rcases hdv with rfl | rfl | rfl <;> decide)
        (by rcases hdv with rfl | rfl | rfl <;> decide) (ConstLex.identShort_minus d)
      simpa using this
    have s2 := step_floatMag e m bits (src := src) (pre := pre ++ ['-']) (post := post) (c := c)
      (by rw [h]; simp) hc
    have hpos : 0 < (Decompile.Convert.floatMagnitude e m bits).length := by
      rw [← String.length_toList, hd]; simp
    exact (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.tok s1 (by omega) (by simp))
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.tok s2 (by simp; omega)
        (by simp [floatMagTok]; split <;> simp)) (by simp)).congr rfl
      (by simp [String.length_toList]; omega) rfl rfl

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.Float
