module

public import Silmaril.Logic.Lem.Surface.Lexer.Priority.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Atoms
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Runs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Quoted
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Trivia

/-! # Competing prefixes in the Lem character grammar -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

set_option maxRecDepth 5000 in
theorem word_eq {s : String} (h : VariableText s.toList) : word s = identifierKind s := by
  have hv : s.toList.head?.any initial = true := by
    obtain ⟨c, cs, eq, hc, _⟩ := h
    rw [eq]; exact hc
  unfold word
  split <;> try rfl
  unfold infixInfo
  split <;> first | rfl | contradiction | skip
  have he : identifierKind s = .name s := by
    have hn : s ∉ symbolWords := by
      simp only [symbolWords, List.mem_cons, List.not_mem_nil, or_false, not_or]
      repeat' apply And.intro
      all_goals assumption
    simp [identifierKind, show s ≠ "true" by assumption, show s ≠ "false" by assumption, hn]
  rw [he]
  split <;> first | rfl | rename_i eq; rw [eq] at hv; contradiction

private theorem digit_line {c : Char} (h : c.isDigit) : lineChar c := by
  simp [lineChar]; constructor <;> rintro rfl <;> contradiction

theorem directive_start {p cs q rest} (hd : Directive p cs q rest) :
    ∃ xs, SkipStart xs ∧ '#' :: cs = xs ++ rest ∧ 3 ≤ xs.length := by
  cases hd with
  | @line spaces ds notes rest n hs hn hv he ht =>
    have ha := (decimal_run.mp ⟨hv, he⟩).1.1
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [List.all_cons, Bool.and_eq_true] at ha
      have hl : (ds ++ notes).all lineChar := by
        simp only [List.all_append, Bool.and_eq_true]
        exact ⟨List.all_eq_true.mpr (fun c hc => digit_line (List.all_eq_true.mp ha.2 c hc)), ht⟩
      exact ⟨_, .line hs ha.1 hl, by simp, by simp; omega⟩

theorem directive_of_start (p : Position) {cs xs rest}
    (h : SkipStart xs) (he : '#' :: cs = xs ++ rest) : ∃ q, Directive p cs q rest := by
  cases h with
  | comment => simp at he
  | @line spaces c notes hs hd hl =>
    obtain ⟨hn, hv⟩ := decimal_run.mpr ⟨run_max Char.isDigit (c :: notes), rfl⟩
    have ht : (c :: notes).all lineChar := by simp [digit_line hd, hl]
    have hq := Directive.line (p := p) (rest := rest) hs (by simp [hd]) hn hv (line_drop ht Char.isDigit)
    simp only [List.cons_append, List.cons.injEq, true_and] at he
    rw [he]
    simp only [List.append_assoc, List.takeWhile_append_dropWhile] at hq
    exact ⟨_, by simpa using hq⟩

private theorem no_skip {p xs rest k ys} (h : Lexical p xs rest k)
    (hp : ys <+: xs ++ rest) (hs : SkipStart ys) : False := by
  cases h with
  | atom ho _ =>
    cases hs with
    | comment => exact ho.1 hp
    | line hw hd hl =>
      obtain ⟨rs, he⟩ := hp
      have hc := congrArg List.head? he
      simp at hc
      cases hc
      obtain ⟨q, hq⟩ := directive_of_start p (.line hw hd hl) he.symm
      exact ho.2.2.2.2.2 rfl ⟨q, rs, hq⟩
  | backend | string => obtain ⟨_, he⟩ := hp; cases hs <;> simp at he

theorem lexical_unique {p xs rs k ys ts l} (h : Lexical p xs rs k) (g : Lexical p ys ts l)
    (eq : xs ++ rs = ys ++ ts) : xs = ys ∧ rs = ts ∧ k = l := by
  cases h <;> cases g
  case atom.atom _ _ _ h _ _ _ g =>
    have he := (atom_read h).symm.trans ((congrArg readAtom eq).trans (atom_read g))
    simpa [and_assoc, and_comm, and_left_comm] using he
  case backend.backend xs hx ys hy =>
    simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq, true_and] at eq
    have hx := run_split (show Run backendChar xs ('`' :: rs) from ⟨hx, rfl⟩)
    have hy := run_split (show Run backendChar ys ('`' :: ts) from ⟨hy, rfl⟩)
    rw [eq, hy.1, hy.2] at hx
    grind
  case string.string xs raw text hx ys raw' text' hy =>
    simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq, true_and] at eq
    let n := xs.length + ys.length + 1
    have hx := closed_string hx p rs n (by unfold n; omega)
    have hy := closed_string hy p ts n (by unfold n; omega)
    rw [eq, hy] at hx
    simp [Literal.stringBytes, String.fromUTF8?, text.isValidUTF8, text'.isValidUTF8] at hx
    have : rs = ts := by grind
    subst ts
    simp_all [String.toByteArray_inj]
  all_goals have hh := congrArg List.head? eq; simp at hh <;> grind [Ordinary]

private theorem form_of_lexical {p xs rest k} (h : Lexical p xs rest k) : TokenForm xs k := by
  cases h with
  | backend ha => exact .backend ha
  | string hb => exact .string hb
  | atom _ h =>
    generalize _ :: _ = ys at h ⊢
    cases h with
    | ident hv _ => rw [word_eq (by simpa using hv)]; exact .ident hv
    | tyvar hv _ => exact .tyvar hv
    | nvar hv _ => exact .nvar hv
    | escaped hn hr => exact .escaped hn hr.1
    | pair hp => exact .pair hp
    | bit => exact .bit
    | char hc => exact .char hc
    | punct hc _ _ => exact .punct hc
    | symbolic hc hn _ hr => exact .symbolic hc hn hr.1
    | num hv =>
      cases hv with
      | dec hn hv _ _ => exact .dec hn hv
      | prefixed hn hv _ => exact .based hn hv

-- Extending a spelling by a single admissible character contradicts maximality.
private theorem stop {xs rest ok} (hm : Longest xs rest)
    (extend : ∀ c, ok c = true → ∃ k, TokenForm (xs ++ [c]) k) :
    rest.head?.any ok = false := by
  cases rest with
  | nil => rfl
  | cons c cs =>
    apply Bool.eq_false_iff.mpr
    intro hc
    have := (hm _ ⟨cs, by simp⟩ (.inl (extend c hc))).length_le
    simp at this; omega

private theorem var_extend {xs c} (h : VariableText xs) (hc : identChar c) :
    VariableText (xs ++ [c]) := by
  obtain ⟨d, ds, rfl, hd, ht⟩ := h
  exact ⟨d, ds ++ [c], rfl, hd, by simpa [List.all_append, ht, identChar] using hc⟩

private theorem num_extend {base a xs n c d} (h : Numeral base a xs n)
    (hd : HexDigit c d) (lt : d < base) : Numeral base a (xs ++ [c]) (n * base + d) := by
  induction h with
  | nil => exact .cons hd lt .nil
  | cons he le _ ih => exact .cons he le ih

private theorem num_end {base xs rest} (hm : Longest xs rest)
    (ext : ∀ c d, HexDigit c d → d < base → ∃ k, TokenForm (xs ++ [c]) k) : DigitEnd base rest := by
  intro c d hc hd
  apply Nat.le_of_not_gt
  intro lt
  cases rest with
  | nil => contradiction
  | cons b cs =>
    cases Option.some.inj hc
    have := (hm _ ⟨cs, by simp⟩ (.inl (ext c d hd lt))).length_le
    simp at this; omega

private theorem lower_eq {c d : Char} (hl : 'a'.toNat ≤ d.toNat) (hu : d.toNat ≤ 'z'.toNat) :
    c.toLower = d ↔ c = d ∨ c.toNat + 32 = d.toNat := by
  simp only [← Char.toNat_inj, Char.toLower, Char.toNat, UInt32.le_iff_toNat_le]
  split <;> rename_i hc <;> have h := hc
  all_goals simp at h hl hu; simp [UInt32.toNat_add]; omega

theorem radix_exact (c : Char) :
    radix c = if c = 'x' ∨ c = 'X' then 16 else if c = 'o' ∨ c = 'O' then 8
      else if c = 'b' ∨ c = 'B' then 2 else 0 := by
  have eq (d u : Char) (hl : 'a'.toNat ≤ d.toNat) (hu : d.toNat ≤ 'z'.toNat)
      (hv : u.toNat + 32 = d.toNat) : c.toLower = d ↔ c = d ∨ c = u := by
    rw [lower_eq hl hu, ← hv, Nat.add_right_cancel_iff, Char.toNat_inj]
  simp only [← eq 'x' 'X' (by decide) (by decide) rfl, ← eq 'o' 'O' (by decide) (by decide) rfl,
    ← eq 'b' 'B' (by decide) (by decide) rfl]
  unfold radix; generalize c.toLower = d; split <;> simp_all

private theorem digit_radix {b : Char} (hd : b.isDigit) : radix b = 0 := by
  rw [radix_exact]; repeat' split
  all_goals first | rfl | rename_i he; rcases he with rfl|rfl <;> contradiction

private theorem no_radix {xs rest n} (h : Numeral 10 0 xs n) (hm : Longest xs rest) :
    ¬ RadixPrefix (xs ++ rest) := by
  rintro ⟨b, c, d, tail, he, hd, lt⟩
  have hc := TokenForm.based (b := b) (xs := [c]) (by simp) (.cons hd lt .nil)
  have hp := hm _ ⟨tail, he.symm⟩ (.inl ⟨_, hc⟩)
  have ha := ((decimal_run (rest := [])).mp ⟨h, by simp [DigitEnd]⟩).1.1
  rw [digit_radix (List.all_eq_true.mp ha b (hp.subset (by simp)))] at lt
  omega

private theorem no_single_pair {c rest} (hm : Longest [c] rest) : NoPair c rest := by
  intro d hd hp
  cases rest with
  | nil => contradiction
  | cons b cs =>
    cases Option.some.inj hd
    have := (hm _ ⟨cs, rfl⟩ (.inl ⟨_, .pair hp⟩)).length_le
    simp at this

private theorem no_op_pair {c xs rest} (hm : Longest (c :: xs) rest)
    (hc : punctuation c = false) (ha : xs.all opChar) : NoPair c (xs ++ rest) := by
  cases xs with
  | nil => exact no_single_pair hm
  | cons b cs =>
    intro d hd hp
    cases Option.some.inj hd
    have hb := List.all_eq_true.mp ha b (by simp)
    simp [PairSymbol, ← String.toList_inj] at hp
    rcases hp with h|h|h|h|h|h <;> obtain ⟨rfl, rfl⟩ := h <;> simp_all [punctuation, opChar]

private theorem no_escaped {rest} (hm : Longest ['\\'] rest) (hh : rest.head? = some '\\') :
    rest[1]?.any escapeChar = false := by
  rcases rest with _|⟨d, _|⟨c, cs⟩⟩
  · contradiction
  · rfl
  cases Option.some.inj hh
  change escapeChar c = false
  apply Bool.eq_false_iff.mpr
  intro hc
  have := (hm _ ⟨cs, rfl⟩ (.inl ⟨_, .escaped (xs := [c]) (by simp) (by simp [hc])⟩)).length_le
  simp at this

private theorem ordinary {p c cs} (h : c ∉ ['(', ' ', '\t', '\n', '"', '`', '#']) :
    Ordinary p c cs := by
  simp [Ordinary, horizontal] at *
  grind

private theorem punct_ordinary {p c cs} (hc : punctuation c) (hm : Longest [c] cs) :
    Ordinary p c cs := by
  by_cases he : c = '('
  · subst c
    refine ⟨?_, rfl, by decide, by decide, by decide, by simp⟩
    intro hp
    have := (hm _ hp (.inr .comment)).length_le
    simp at this
  apply ordinary
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [punctuation] at *

private theorem bit_ordinary {p c cs} (hm : Longest ['#', c] cs) : Ordinary p '#' (c :: cs) := by
  refine ⟨by simp, rfl, by decide, by decide, by decide, ?_⟩
  rintro _ ⟨q, rest, h⟩
  obtain ⟨xs, hs, he, hn⟩ := directive_start h
  have := (hm _ ⟨rest, he.symm⟩ (.inr hs)).length_le
  simp at this; omega

private theorem char_ordinary {p cs} : Ordinary p '#' ('\'' :: cs) := by
  refine ⟨by simp, rfl, by decide, by decide, by decide, ?_⟩
  rintro _ ⟨q, rest, h⟩
  have := directive_read h
  rw [show lineDirective p ('\'' :: cs) = none from rfl] at this
  contradiction

private theorem lexical_of_longest {p xs rest k} (h : TokenForm xs k) (hm : Longest xs rest) :
    Lexical p xs rest k := by
  cases h with
  | ident hv =>
    rw [← word_eq (by simpa using hv)]
    exact ident p hv (stop hm fun _ hc => ⟨_, .ident (var_extend hv hc)⟩)
  | tyvar hv =>
    exact .atom (ordinary (by decide)) (.tyvar hv (stop hm fun _ hc => ⟨_, .tyvar (var_extend hv hc)⟩))
  | nvar hv =>
    exact .atom (ordinary (by decide)) (.nvar hv (stop hm fun _ hc => ⟨_, .nvar (var_extend hv hc)⟩))
  | dec hn hv =>
    apply numeric p (.dec hn hv ?_ (no_radix hv hm))
    exact num_end hm fun _ _ hd lt => ⟨_, .dec (by simp) (num_extend hv hd lt)⟩
  | based hn hv =>
    apply numeric p (.prefixed hn hv ?_)
    exact num_end hm fun _ _ hd lt => ⟨_, .based (by simp) (num_extend hv hd lt)⟩
  | @escaped xs hn hv =>
    refine .atom (ordinary (by decide)) (.escaped hn ⟨hv, stop hm ?_⟩)
    exact fun c hc => ⟨_, .escaped (xs := xs ++ [c]) (by simp) (by simp [hv, hc])⟩
  | pair hp =>
    apply Lexical.atom _ (.pair hp)
    apply ordinary
    have := pair_head hp
    simp at this
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | bit => exact .atom (bit_ordinary hm) .bit
  | char hc => exact .atom char_ordinary (.char hc)
  | punct hc =>
    exact .atom (punct_ordinary hc hm) (.punct hc (no_single_pair hm) (by rintro rfl; exact no_escaped hm))
  | @symbolic c xs hc hn ha =>
    have ho : Ordinary p c (xs ++ rest) := by
      apply ordinary
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [opChar] at hc
    refine .atom ho (.symbolic hc hn (no_op_pair hm hn ha) ⟨ha, stop hm ?_⟩)
    exact fun d hd => ⟨_, .symbolic (xs := xs ++ [d]) hc hn (by simp [ha, hd])⟩
  | backend hv => exact .backend hv
  | string hv => exact .string hv

-- A match exists and its length is bounded by the remaining input.
-- Uniqueness of the guarded lexical judgment then identifies this maximal match.
private theorem greatest {cs : List Char} {P : List Char → Prop} (h : ∃ xs, xs <+: cs ∧ P xs) :
    ∃ xs, xs <+: cs ∧ P xs ∧ ∀ ys, ys <+: cs → P ys → ys <+: xs := by
  have go (n : Nat) (hb : ∀ xs, xs <+: cs → P xs → xs.length ≤ n) :
      ∃ xs, xs <+: cs ∧ P xs ∧ ∀ ys, ys <+: cs → P ys → ys <+: xs := by
    induction n with
    | zero =>
      obtain ⟨xs, hp, hx⟩ := h
      exact ⟨xs, hp, hx, fun ys hy hv => List.prefix_of_prefix_length_le hy hp (by have := hb ys hy hv; omega)⟩
    | succ n ih =>
      by_cases he : ∃ xs, xs <+: cs ∧ P xs ∧ xs.length = n + 1
      · obtain ⟨xs, hp, hx, eq⟩ := he
        exact ⟨xs, hp, hx, fun ys hy hv => List.prefix_of_prefix_length_le hy hp (eq.symm ▸ hb ys hy hv)⟩
      apply ih
      intro xs hp hx
      have := hb xs hp hx
      have : xs.length ≠ n + 1 := fun eq => he ⟨xs, hp, hx, eq⟩
      omega
  exact go cs.length fun _ hp _ => hp.length_le

theorem lexical_iff {p xs rest k} : Lexical p xs rest k ↔ TokenForm xs k ∧ Longest xs rest := by
  refine ⟨fun h => ?_, fun ⟨hf, hm⟩ => lexical_of_longest hf hm⟩
  have hf := form_of_lexical h
  obtain ⟨ys, ⟨ts, he⟩, ⟨l, hl⟩, hm⟩ := greatest (cs := xs ++ rest)
    (P := fun ys => ∃ l, TokenForm ys l) ⟨xs, List.prefix_append .., k, hf⟩
  have hy : Longest ys ts := by
    intro zs hp hz
    rw [he] at hp
    exact hz.elim (hm zs hp) (fun hs => (no_skip h hp hs).elim)
  obtain ⟨rfl, rfl, _⟩ := lexical_unique h (lexical_of_longest hl hy) he.symm
  exact ⟨hf, hy⟩

private theorem prefix_bytes {xs ys cs : List Char} (hx : xs <+: cs) (hy : ys <+: cs) :
    ys <+: xs ↔ byteSize ys ≤ byteSize xs := by
  constructor
  · rintro ⟨zs, rfl⟩; simp
  intro le
  rcases List.prefix_or_prefix_of_prefix hy hx with hp | ⟨zs, rfl⟩
  · exact hp
  rw [size_app] at le
  have := length_le_size zs
  have : zs = [] := List.length_eq_zero_iff.mp (by omega)
  simp [this]

theorem longest_bytes {xs rest} : Longest xs rest ↔
    ∀ ys, ys <+: xs ++ rest → ((∃ k, TokenForm ys k) ∨ SkipStart ys) → byteSize ys ≤ byteSize xs :=
  ⟨fun hm ys hp h => (prefix_bytes (List.prefix_append ..) hp).mp (hm ys hp h),
   fun hm ys hp h => (prefix_bytes (List.prefix_append ..) hp).mpr (hm ys hp h)⟩

theorem skip_wins {xs ys cs k} (h : SkipStart xs) (hf : TokenForm ys k)
    (hx : xs <+: cs) (hy : ys <+: cs) : ys <+: xs ∧ ys.length < xs.length := by
  have hl : Lexical {file := ""} ys [] k := lexical_of_longest hf (fun _ hp _ => by simpa using hp)
  have lt : ys.length < xs.length := by
    apply Nat.lt_of_not_ge
    intro he
    exact no_skip hl (List.prefix_append_of_prefix (List.prefix_of_prefix_length_le hx hy he)) h
  exact ⟨List.prefix_of_prefix_length_le hy hx (Nat.le_of_lt lt), lt⟩

private theorem partition_scan {p g cs ts} (h : Partition p g cs ts) : ScanSyntax p g cs (.ok ts) := by
  induction h with
  | eof => exact .eof
  | whitespace hw _ ih => exact .whitespace hw ih
  | comment hb _ ih => exact .comment hb ih
  | directive hd le _ ih => exact .directive hd le ih
  | token hf hm _ ih => exact .token (lexical_of_longest hf hm) ih

private theorem scan_partition {p g cs r} (h : ScanSyntax p g cs r) :
    ∀ ts, r = .ok ts → Partition p g cs ts := by
  induction h with
  | eof => intro _ he; cases he; exact .eof
  | whitespace hw _ ih => exact fun _ he => .whitespace hw (ih _ he)
  | comment hb _ ih => exact fun _ he => .comment hb (ih _ he)
  | directive hd le _ ih => exact fun _ he => .directive hd le (ih _ he)
  | token hl _ ih =>
    intro _ he
    cases ‹Except _ _› <;> cases he
    obtain ⟨hf, hm⟩ := lexical_iff.mp hl
    exact .token hf hm (ih _ rfl)
  | fault => simp

theorem partition_iff {p g cs ts} : Partition p g cs ts ↔ ScanSyntax p g cs (.ok ts) :=
  ⟨partition_scan, fun h => scan_partition h ts rfl⟩

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
