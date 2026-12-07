module

public import Silmaril.Wasm.Wax.Full.LexInt.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseProfile

@[expose] public section

/-! # Decimal `INT` tokens of the production Wax lexer: proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open PF PF2 PF3 PR

/-- The repeated part of `num`: an optional `_` then a digit. -/
abbrev numTail : Re := Re.seq (Re.opt (Re.lit "_")) (Re.sat isDigit)

@[simp] theorem eraseDups_one (x : Nat) : [x].eraseDups = [x] := rfl

theorem mem_opt {a : Re} {cs : Array Char} {i x : Nat} :
    x ∈ Re.opt a cs i ↔ x = i ∨ x ∈ a cs i := by
  simp [Re.opt, Re.alt, Re.eps, List.mem_eraseDups]

theorem mem_seq {a b : Re} {cs : Array Char} {i x : Nat} :
    x ∈ Re.seq a b cs i ↔ ∃ y ∈ a cs i, x ∈ b cs y := by
  simp [Re.seq, List.mem_eraseDups]

theorem mem_alt {a b : Re} {cs : Array Char} {i x : Nat} :
    x ∈ Re.alt a b cs i ↔ x ∈ a cs i ∨ x ∈ b cs i := by
  simp [Re.alt, List.mem_eraseDups]

theorem eq_nil_of_forall {l : List Nat} (h : ∀ x, x ∉ l) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr h

theorem seq_nil_of {a b : Re} {cs : Array Char} {i : Nat} (h : ∀ y ∈ a cs i, b cs y = []) :
    Re.seq a b cs i = [] :=
  eq_nil_of_forall fun x hx => by
    obtain ⟨y, hy, hx⟩ := mem_seq.mp hx
    rw [h y hy] at hx
    exact List.not_mem_nil hx

theorem sat_cons {p : Char → Bool} {cs : Array Char} {j : Nat} {d : Char} (hj : cs[j]? = some d)
    (hp : p d = true) : Re.sat p cs j = [j + 1] := by
  have hlt : j < cs.size := by
    rcases Nat.lt_or_ge j cs.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hj
  have : cs[j] = d := by simpa [hlt] using hj
  simp [Re.sat, hlt, this, hp]

theorem lit_underscore_nil {cs : Array Char} {j : Nat} {d : Char} (hj : cs[j]? = some d)
    (hd : d ≠ '_') : Re.lit "_" cs j = [] :=
  lit_nil_of_ne (k := 0) (by decide) (by rw [Nat.add_zero, hj]; simpa using hd)

theorem numTail_digit {cs : Array Char} {j : Nat} {d : Char} (hj : cs[j]? = some d)
    (hd : isDigit d = true) : numTail cs j = [j + 1] := by
  have hu : d ≠ '_' := by rintro rfl; exact absurd hd (by decide)
  have : Re.opt (Re.lit "_") cs j = [j] := by
    simp [Re.opt, Re.alt, Re.eps, lit_underscore_nil hj hu]
  simp [numTail, Re.seq, this, sat_cons hj hd]

/-- A scalar that ends a decimal digit run (`num`): neither a digit nor `_`. `IntStop` implies it.
-/
def NumStop (c : Char) : Prop := isDigit c = false ∧ c ≠ '_'

theorem IntStop.numStop {c : Char} (hc : IntStop c) : NumStop c := ⟨hc.1, hc.2.1⟩

theorem numTail_stop_num {cs : Array Char} {j : Nat} {c : Char} (hj : cs[j]? = some c)
    (hc : NumStop c) : numTail cs j = [] := by
  have : Re.opt (Re.lit "_") cs j = [j] := by
    simp [Re.opt, Re.alt, Re.eps, lit_underscore_nil hj hc.2]
  have hs : Re.sat isDigit cs j = [] :=
    sat_nil (fun c' hc' => by rw [hj] at hc'; cases hc'; exact hc.1)
  simp [numTail, Re.seq, this, hs]

/-- The `star` loop on a run of `t` successful steps from `j`, ending in a failing step. -/
theorem loop_mem {a : Re} {cs : Array Char} : ∀ (t fuel : Nat) (R : List Nat) (j : Nat),
    (∀ s < t, a cs (j + s) = [j + s + 1]) → a cs (j + t) = [] → t < fuel →
    (∀ x ∈ R, x ≤ j) →
    ∀ x, x ∈ Re.star.loop a cs fuel R [j] ↔ x ∈ R ∨ (j < x ∧ x ≤ j + t)
  | 0, fuel + 1, R, j, _, hstop, _, _ => by
    intro x
    simp only [Nat.add_zero] at hstop
    simp [Re.star.loop, hstop]
    omega
  | t + 1, fuel + 1, R, j, hrun, hstop, hfuel, hR => by
    intro x
    have h0 : a cs j = [j + 1] := by simpa using hrun 0 (by omega)
    have hnotin : (j + 1) ∉ R := fun h => by have := hR _ h; omega
    have hnew : (([j].flatMap (a cs)).eraseDups.filter (fun y => !R.contains y)) = [j + 1] := by
      simp [h0, hnotin]
    rw [Re.star.loop]
    simp only [hnew, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [loop_mem t fuel (R ++ [j + 1]) (j + 1)
      (fun s hs => by
        have := hrun (s + 1) (by omega)
        rw [show j + 1 + s = j + (s + 1) by omega]
        exact this)
      (by rw [show j + 1 + t = j + (t + 1) by omega]; exact hstop) (by omega)
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have := hR y hy; omega
        · simp at hy; omega) x]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · right; omega
      · right; omega
    · rintro (h | h)
      · exact .inl (.inl h)
      · by_cases hx : x = j + 1
        · exact .inl (.inr hx)
        · right; omega


/-! ## The digit run in the source -/

section Run

variable {cs : Array Char} {pre ds post : List Char} {c : Char}

theorem run_digit (hds : DecRun ds) (h : cs.toList = pre ++ ds ++ c :: post) :
    ∀ s < ds.length, ∃ d, cs[pre.length + s]? = some d ∧ isDigit d = true := by
  intro s hs
  refine ⟨ds[s], ?_, hds.2 _ (List.getElem_mem hs)⟩
  rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hs]
  simp

theorem run_stop (h : cs.toList = pre ++ ds ++ c :: post) :
    cs[pre.length + ds.length]? = some c := by
  rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_right (by omega)]
  simp

theorem run_lt (h : cs.toList = pre ++ ds ++ c :: post) : pre.length + ds.length < cs.size := by
  have := congrArg List.length h
  simp at this
  omega

theorem star_mem_num (hds : DecRun ds) (hc : NumStop c) (h : cs.toList = pre ++ ds ++ c :: post)
    (x : Nat) : x ∈ Re.star numTail cs (pre.length + 1) ↔
      pre.length + 1 ≤ x ∧ x ≤ pre.length + ds.length := by
  have hk : 0 < ds.length := List.length_pos_iff.mpr hds.1
  have hrun := run_digit hds h
  have hlt := run_lt h
  unfold Re.star
  rw [loop_mem (ds.length - 1) (cs.size + 1) [pre.length + 1] (pre.length + 1)
    (fun s hs => by
      obtain ⟨d, hd, hdig⟩ := hrun (s + 1) (by omega)
      rw [show pre.length + 1 + s = pre.length + (s + 1) by omega]
      exact numTail_digit hd hdig)
    (by
      rw [show pre.length + 1 + (ds.length - 1) = pre.length + ds.length by omega]
      exact numTail_stop_num (run_stop h) hc)
    (by omega) (fun y hy => by simp at hy; omega) x]
  simp only [List.mem_singleton]
  omega

theorem num_mem_num (hds : DecRun ds) (hc : NumStop c) (h : cs.toList = pre ++ ds ++ c :: post)
    (x : Nat) : x ∈ num cs pre.length ↔ pre.length + 1 ≤ x ∧ x ≤ pre.length + ds.length := by
  obtain ⟨d, hd, hdig⟩ := run_digit hds h 0 (List.length_pos_iff.mpr hds.1)
  rw [Nat.add_zero] at hd
  have hs : Re.sat isDigit cs pre.length = [pre.length + 1] := sat_cons hd hdig
  unfold num
  rw [mem_seq, hs]
  simp only [List.mem_singleton, exists_eq_left]
  exact star_mem_num hds hc h x

/-- `numTail_stop` with the original `IntStop` hypothesis. -/
theorem numTail_stop {cs : Array Char} {j : Nat} {c : Char} (hj : cs[j]? = some c)
    (hc : IntStop c) : numTail cs j = [] :=
  numTail_stop_num hj (IntStop.numStop hc)

/-- `star_mem` with the original `IntStop` hypothesis. -/
theorem star_mem (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post)
    (x : Nat) : x ∈ Re.star numTail cs (pre.length + 1) ↔
      pre.length + 1 ≤ x ∧ x ≤ pre.length + ds.length :=
  star_mem_num hds (IntStop.numStop hc) h x

/-- `num_mem` with the original `IntStop` hypothesis. -/
theorem num_mem (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post)
    (x : Nat) : x ∈ num cs pre.length ↔ pre.length + 1 ≤ x ∧ x ≤ pre.length + ds.length :=
  num_mem_num hds (IntStop.numStop hc) h x

theorem lit0x_nil' (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post) :
    Re.lit "0x" cs pre.length = [] := by
  apply lit_nil_of_ne (k := 1) (by decide)
  by_cases h1 : 1 < ds.length
  · obtain ⟨d, hd, hdig⟩ := run_digit hds h 1 h1
    rw [hd]; intro he; simp at he; subst he; exact absurd hdig (by decide)
  · have hk : ds.length = 1 := by have := List.length_pos_iff.mpr hds.1; omega
    have hstop := run_stop h
    rw [hk] at hstop
    rw [hstop]; intro he; simp at he; exact hc.2.2.2.2.2 he

theorem int_mem (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post)
    (x : Nat) : x ∈ Lex.int cs pre.length ↔ pre.length + 1 ≤ x ∧ x ≤ pre.length + ds.length := by
  unfold Lex.int
  rw [mem_alt, seq_nil (lit0x_nil' hds hc h)]
  simp only [List.not_mem_nil, or_false]
  exact num_mem hds hc h x

/-- The fold of `Re.longest`, bounded above. -/
theorem longest_fold_le {i k : Nat} : ∀ (L : List Nat) (acc : Option Nat),
    (∀ j ∈ L, j - i ≤ k) → (∀ v, acc = some v → v ≤ k) →
    ∀ v, L.foldl (fun acc j => some (max (acc.getD 0) (j - i))) acc = some v → v ≤ k
  | [], acc, _, hacc, v, hv => hacc v hv
  | j :: L, acc, hL, hacc, v, hv => by
    refine longest_fold_le L _ (fun j' h' => hL j' (by simp [h'])) (fun w hw => ?_) v hv
    cases hw
    have := hL j (by simp)
    cases acc with
    | none => simp; omega
    | some a => have := hacc a rfl; simp; omega

/-- The fold of `Re.longest`, bounded below once `i + k` is seen. -/
theorem longest_fold_ge {i k : Nat} : ∀ (L : List Nat) (acc : Option Nat),
    (i + k ∈ L ∨ ∃ v, acc = some v ∧ k ≤ v) →
    ∃ v, L.foldl (fun acc j => some (max (acc.getD 0) (j - i))) acc = some v ∧ k ≤ v
  | [], acc, h => by
    rcases h with h | h
    · simp at h
    · exact h
  | j :: L, acc, h => by
    rcases h with h | ⟨v, hv, hk⟩
    · rcases List.mem_cons.mp h with h | h
      · subst h
        exact longest_fold_ge L _ (.inr ⟨_, rfl, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩)
      · exact longest_fold_ge L _ (.inl h)
    · subst hv
      exact longest_fold_ge L _
        (.inr ⟨_, rfl, Nat.le_trans (by simpa using hk) (Nat.le_max_left _ _)⟩)

theorem longest_eq {r : Re} {cs : Array Char} {i k : Nat} (hmem : i + k ∈ r cs i)
    (hle : ∀ j ∈ r cs i, j ≤ i + k) : Re.longest r cs i = some k := by
  obtain ⟨v, hv, hkv⟩ := longest_fold_ge (i := i) (k := k) (r cs i) none (.inl hmem)
  have hvk := longest_fold_le (i := i) (k := k) (r cs i) none
    (fun j hj => by have := hle j hj; omega) (fun _ h => by cases h) v hv
  unfold Re.longest
  rw [hv, show v = k by omega]

end Run

section Rules

variable {cs : Array Char} {pre ds post : List Char} {c : Char}

theorem digit_ne {d : Char} (hd : isDigit d = true) :
    d ≠ ' ' ∧ d ≠ '\t' ∧ d ≠ '\r' ∧ d ≠ '\n' ∧ d ≠ '/' ∧ d ≠ '"' ∧ d ≠ '\'' ∧ d ≠ '_' ∧
      d ≠ 'n' ∧ d ≠ '.' ∧ d ≠ 'e' ∧ d ≠ 'E' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rintro rfl; exact absurd hd (by decide))

theorem digit_not_idStart {d : Char} (hd : isDigit d = true) : idStart d = false := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def] at hd
  have h1 := hd.1; have h2 := hd.2
  simp only [UInt32.le_iff_toNat_le] at h1 h2
  simp only [idStart, Identifier.asciiStart, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Char.le_def, UInt32.le_iff_toNat_le, Char.toNat]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp_all <;> omega

/-- No fixed spelling starts with a digit. -/
theorem fixed_head_not_digit :
    (fixedTokens.all fun p => match p.1.toList[0]? with
      | some c0 => !isDigit c0 | none => false) = true := by
  decide

theorem fixed_nil_at_digit {i : Nat} {d : Char} (hi : cs[i]? = some d) (hd : isDigit d = true)
    {s : String} {t : Token} (hmem : (s, t) ∈ fixedTokens) : Re.lit s cs i = [] := by
  have hall := List.all_eq_true.mp fixed_head_not_digit (s, t) hmem
  simp only at hall
  split at hall
  · rename_i c0 hc0
    have hne : c0 ≠ d := by rintro rfl; simp [hd] at hall
    have hlen : 0 < s.toList.length := by
      rcases Nat.lt_or_ge 0 s.toList.length with h | h
      · exact h
      · simp [List.getElem?_eq_none h] at hc0
    exact lit_nil_of_ne (k := 0) hlen (by rw [Nat.add_zero, hi, hc0]; simpa using hne.symm)
  · simp at hall

theorem at_run (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post)
    {y : Nat} (h1 : pre.length + 1 ≤ y) (h2 : y ≤ pre.length + ds.length) :
    ∃ d, cs[y]? = some d ∧ d ≠ '.' ∧ d ≠ 'e' ∧ d ≠ 'E' := by
  by_cases hy : y < pre.length + ds.length
  · obtain ⟨d, hd, hdig⟩ := run_digit hds h (y - pre.length) (by omega)
    rw [show pre.length + (y - pre.length) = y by omega] at hd
    have := digit_ne hdig
    exact ⟨d, hd, this.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [show y = pre.length + ds.length by omega]
    exact ⟨c, run_stop h, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩

theorem lit_char_nil {y : Nat} {d : Char} {s : String} (hy : cs[y]? = some d)
    (hs : 0 < s.toList.length) (hne : some d ≠ s.toList[0]?) : Re.lit s cs y = [] :=
  lit_nil_of_ne (k := 0) hs (by rw [Nat.add_zero, hy]; exact hne)

theorem decfloat_nil (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post) :
    decfloat cs pre.length = [] := by
  have hdot : ∀ y ∈ num cs pre.length, Re.lit "." cs y = [] := fun y hy => by
    obtain ⟨h1, h2⟩ := (num_mem hds hc h y).mp hy
    obtain ⟨d, hd, hne, -, -⟩ := at_run hds hc h h1 h2
    exact lit_char_nil hd (by decide) (by simpa using hne)
  unfold decfloat
  apply alt_nil
  · apply seq_nil_of
    intro y hy
    apply seq_nil_of
    intro z hz
    rcases mem_opt.mp hz with rfl | hz
    · obtain ⟨h1, h2⟩ := (num_mem hds hc h z).mp hy
      obtain ⟨d, hd, -, he, hE⟩ := at_run hds hc h h1 h2
      exact seq_nil (sat_nil fun c' hc' => by
        rw [hd] at hc'; cases hc'; simp [he, hE])
    · rw [seq_nil (hdot y hy)] at hz; exact absurd hz (List.not_mem_nil)
  · exact seq_nil_of fun y hy => seq_nil (hdot y hy)

theorem float_none (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post) :
    ruleMatch cs pre.length .float = none := by
  obtain ⟨d, hd, hdig⟩ := run_digit hds h 0 (List.length_pos_iff.mpr hds.1)
  rw [Nat.add_zero] at hd
  have h0x := lit0x_nil' hds hc h
  have hnan : Re.lit "nan:0x" cs pre.length = [] :=
    lit_char_nil hd (by decide) (by simpa using (digit_ne hdig).2.2.2.2.2.2.2.2.1)
  simp only [ruleMatch]
  exact longest_none (alt_nil (decfloat_nil hds hc h)
    (alt_nil (alt_nil (seq_nil h0x) (seq_nil h0x)) (seq_nil hnan)))

theorem int_match (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post) :
    ruleMatch cs pre.length .int = some ds.length := by
  simp only [ruleMatch]
  exact longest_eq ((int_mem hds hc h _).mpr ⟨by have := List.length_pos_iff.mpr hds.1; omega,
    Nat.le_refl _⟩) (fun j hj => ((int_mem hds hc h j).mp hj).2)

/-- **The winning rule** at the start of a decimal run is `int`, with the run's length. -/
theorem best_int (hds : DecRun ds) (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post) :
    best cs pre.length = some (.int, ds.length) := by
  obtain ⟨d, hd, hdig⟩ := run_digit hds h 0 (List.length_pos_iff.mpr hds.1)
  rw [Nat.add_zero] at hd
  have hk : 1 ≤ ds.length := List.length_pos_iff.mpr hds.1
  have hlt : pre.length < cs.size := by have := run_lt h; omega
  have hne := digit_ne hdig
  apply best_of_split (pre := [.white, .newline, .lineComment, .blockComment] ++
      fixedTokens.map (fun (s, t) => .fixed s t))
    (post := [.float, .ident, .string, .charPlain, .charEscape, .charUnicode, .charHex, .eof,
      .complX, .any]) (by simp [rules]) (int_match hds hc h)
  · intro r hr m hm
    exfalso
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl) | ⟨⟨s, t⟩, hmem, rfl⟩
    · have : runLen (fun c => c == ' ' || c == '\t') cs pre.length = 0 :=
        runLen_eq (k := 0) (fun _ h => by omega) (fun c' hc' => by
          rw [Nat.add_zero, hd] at hc'; cases hc'; simp [hne.1, hne.2.1])
      simp [ruleMatch, this] at hm
    · simp [ruleMatch, hd, hne.2.2.1, hne.2.2.2.1] at hm
    · simp [ruleMatch, hd, hne.2.2.2.2.1] at hm
    · simp [ruleMatch, hd, hne.2.2.2.2.1] at hm
    · simp [ruleMatch, fixed_nil_at_digit hd hdig hmem] at hm
  · intro r hr m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [float_none hds hc h] at hm; cases hm
    · simp [ruleMatch, hd, digit_not_idStart hdig, hne.2.2.2.2.2.2.2.1] at hm
    · simp [ruleMatch, hd, hne.2.2.2.2.2.1] at hm
    · simp only [ruleMatch, hd] at hm; split at hm <;> simp_all
    · simp only [ruleMatch, hd] at hm; split at hm <;> simp_all
    · simp only [ruleMatch] at hm
      rw [lit_char_nil hd (by decide) (by simpa using hne.2.2.2.2.2.2.1)] at hm
      simp at hm
    · simp only [ruleMatch, hd] at hm; split at hm <;> simp_all
    · simp only [ruleMatch] at hm
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hm; cases hm
    · exact Nat.le_trans (complX_le hm) hk
    · exact Nat.le_trans (any_le hm) hk

/-- **The lexer step.** At the start of a canonical decimal run `ds` followed by an `IntStop`
scalar, the production `Lex.step` emits exactly the `INT` token spelled `ds`, located at the
run, and advances past it. -/
theorem step_int {src : LexSource} (hds : DecRun ds) (hc : IntStop c)
    (h : src.chars.toList = pre ++ ds ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.int (String.ofList ds), src.loc pre.length (pre.length + ds.length)⟩,
        pre.length + ds.length) := by
  have hb := best_int hds hc h
  have hext := extract_of_list (post := c :: post) h
  simp only [Lex.step, hb, LexSource.text, hext]

end Rules

end Silmaril.Proofs.Wasm.Wax.Full.LexInt
