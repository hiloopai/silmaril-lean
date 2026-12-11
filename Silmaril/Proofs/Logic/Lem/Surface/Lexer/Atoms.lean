module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Literals
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Runs

/-! # Recognition and spelling of ordinary Lem lexemes -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

private theorem latin (xs : List Char) : (String.ofList xs).toUTF8.data.foldl
    (fun s b => s.push (Char.ofNat b.toNat)) "" = escapedName xs := by
  have go (bs : List UInt8) (s : String) :
      (bs.foldl (fun s b => s.push (Char.ofNat b.toNat)) s).toList =
        s.toList ++ bs.map (fun b => Char.ofNat b.toNat) := by
    induction bs generalizing s with
    | nil => simp
    | cons b bs ih => simp [ih, String.toList_push]
  rw [← Array.foldl_toList, ← String.toList_inj, go]
  simp [escapedName, Literal.stringBytes]

private theorem ident_run {xs rest} (h : VariableText xs) (he : rest.head?.any identChar = false) :
    Run continuation xs rest := by
  obtain ⟨c, cs, rfl, hc, ht⟩ := h
  have hv : initial c := hc
  exact ⟨by rw [List.all_cons, Bool.and_eq_true]; exact ⟨by simp [continuation, hv], ht⟩, he⟩

private theorem no_escape {cs : List Char} (h : (cs.takeWhile escapeChar).isEmpty = true) :
    cs.head?.any escapeChar = false := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases he : escapeChar c
    · exact he
    · simp [he] at h

private theorem pair_head {c d} (h : PairSymbol c d) : c ∈ ['~', ';', ':', '[', '|', '.'] := by
  simp only [PairSymbol, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h <;>
    have e := congrArg (fun s : String => s.toList.head?) h <;> simp at e <;> simp [e]

private theorem char_read {xs n} (h : CharCode xs n) (rest : List Char) :
    charLit (xs ++ '\'' :: rest) = some (n, xs.length + 1) := by
  cases h with
  | @plain c hc =>
    have hv : c ≠ '\\' := by rintro rfl; simp [Char.isAlphanum] at hc
    simp only [List.cons_append, List.nil_append, charLit, beq_iff_eq, hv, ↓reduceIte, hc, guard]; rfl
  | escape he => simp [charLit, escape_complete he, guard, Nat.add_assoc]

private theorem no_pair {c d ds} (h : ¬ PairSymbol c d) : NoPair c (d :: ds) := by
  simpa [NoPair] using h

private theorem variable_text (xs : List Char) (h : xs.head?.any initial = true) :
    VariableText (xs.takeWhile continuation) := by
  cases xs with
  | nil => simp at h
  | cons c cs =>
    change initial c = true at h
    have hc : continuation c = true := by simp [continuation, h]
    exact ⟨c, _, List.takeWhile_cons_of_pos hc, h, List.all_takeWhile⟩

private theorem atom_sound {c cs k xs rest} (h : simpleToken c cs = some (k, xs, rest)) :
    xs ++ rest = c :: cs ∧ Atom xs rest k := by
  unfold simpleToken at h
  split at h
  · rename_i hc
    cases h
    refine ⟨by simp, ?_⟩
    exact .ident ⟨_, _, rfl, hc, List.all_takeWhile⟩ (run_max continuation cs).2
  split at h
  · obtain ⟨_, _, _, heq, hs, he⟩ := number_sound (cs := cs) ‹_›
    rw [he] at h
    cases h
    exact ⟨heq.symm, .num hs⟩
  split at h
  · rename_i hc
    cases eq_of_beq hc
    dsimp only at h
    by_cases hn : cs.head? = some '\''
    · cases cs with
      | nil => simp at hn
      | cons d ds =>
        simp at hn
        subst d
        simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero, guard] at h
        split at h <;> cases h
        refine ⟨by simp, ?_⟩
        exact .nvar (variable_text _ ‹_›) (run_max continuation _).2
    · simp only [beq_iff_eq, hn, ↓reduceIte, guard] at h
      split at h <;> cases h
      refine ⟨by simp, ?_⟩
      exact .tyvar (variable_text _ ‹_›) (run_max continuation _).2
  dsimp only at h
  split at h
  case' isTrue hc =>
    split at h
    · rename_i ht
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases cs with _|⟨d, ds⟩
      · simp at hc
      obtain ⟨rfl, hd⟩ := hc
      simp at hd
      subst d
      cases h
      refine ⟨by simp, ?_⟩
      rw [latin]
      exact .escaped (by simpa using ht) (run_max escapeChar ds)
    rename_i ht
    change ¬ (!(List.takeWhile escapeChar (cs.drop 1)).isEmpty) = true at ht
    have hv : (cs.drop 1).head?.any escapeChar = false := no_escape (by simpa using ht)
    have guardSlash : c = '\\' → cs.head? = some '\\' → cs[1]?.any escapeChar = false := by
      simpa using fun _ _ => hv
  case' isFalse hc =>
    have guardSlash : c = '\\' → cs.head? = some '\\' → cs[1]?.any escapeChar = false := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact fun h₁ h₂ => (hc ⟨h₁, h₂⟩).elim
  all_goals
    rcases cs with _ | ⟨d, ds⟩ <;> dsimp only at h
    case' nil => have hp : NoPair c [] := by simp [NoPair]
    case' cons =>
      split at h
      · rename_i hp
        cases h
        refine ⟨by simp, ?_⟩
        exact .pair (List.contains_iff_mem.mp hp)
      rename_i hp'
      have hp := no_pair (ds := ds) (fun h => hp' (List.contains_iff_mem.mpr h))
      split at h
      · rename_i hb
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with hb | hb <;>
          have he := congrArg String.toList hb <;> simp at he <;> obtain ⟨rfl, rfl⟩ := he <;> cases h
        · exact ⟨rfl, .bit (b := false)⟩
        · exact ⟨rfl, .bit (b := true)⟩
      split at h
      · rename_i ha
        have he := congrArg String.toList (eq_of_beq ha)
        simp at he
        obtain ⟨rfl, rfl⟩ := he
        cases e : charLit ds with
        | none => simp [e] at h
        | some pair =>
          obtain ⟨n, m⟩ := pair
          rw [e] at h
          cases h
          refine ⟨by simp, ?_⟩
          obtain ⟨he, hc⟩ := charLit_spec ds n m e
          rw [he]
          exact .char hc
    all_goals
      split at h
      · rename_i hc
        cases h
        refine ⟨by simp, ?_⟩
        exact .punct hc hp guardSlash
      rename_i hc
      simp only [guard] at h
      split at h <;> cases h
      refine ⟨by simp, ?_⟩
      exact .symbolic ‹_› (Bool.eq_false_iff.mpr hc) (by simpa only [List.takeWhile_append_dropWhile] using hp)
        (run_max oper _)

private def OtherHead (c : Char) : Prop :=
  initial c = false ∧ c.isDigit = false ∧ c ≠ '\'' ∧ c ≠ '#'

private theorem head_other {c : Char} (h : opChar c ∨ punctuation c) : OtherHead c := by
  simp only [opChar, punctuation, String.contains_char_eq, decide_eq_true_eq, ← List.mem_append] at h
  have hh : ("!$%&*+-./:<=>?@^|~".toList ++ ".,:;(){}[]\\".toList).all
      (fun x => !initial x && !x.isDigit && x != '\'' && x != '#') = true := by decide
  simpa [OtherHead, and_assoc] using List.all_eq_true.mp hh c h

private theorem pair_ne {c d : Char} (h : c ≠ '#') :
    String.ofList [c, d] ≠ "#0" ∧ String.ofList [c, d] ≠ "#1" ∧ String.ofList [c, d] ≠ "#'" := by
  simp [← String.toList_inj, h]

private abbrev lastToken (c : Char) (cs : List Char) : Option (Kind × List Char × List Char) :=
  if punctuation c then some (.sym (String.singleton c), [c], cs)
  else if opChar c then
    let raw := c :: cs.takeWhile opChar
    some ((if "!?~".contains c then Kind.name (String.ofList raw) else .sym (String.ofList raw)), raw, cs.dropWhile opChar)
  else none

private theorem last_read {c cs} (ho : OtherHead c) (hp : NoPair c cs)
    (hs : c = '\\' → cs.head? = some '\\' → cs[1]?.any escapeChar = false) :
    simpleToken c cs = lastToken c cs := by
  obtain ⟨hi, hd, ha, hb⟩ := ho
  simp only [simpleToken, hi, hd, beq_iff_eq, ha, Bool.false_eq_true, ↓reduceIte]
  split
  case' isTrue he =>
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    have ht : (cs.drop 1).head?.any escapeChar = false := by simpa using hs he.1 he.2
    have hv := (run_split (xs := []) ⟨rfl, ht⟩).1
    change (cs.drop 1).takeWhile (fun x => !ws x && x != '\n') = [] at hv
    simp only [hv, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals
    rcases cs with _|⟨d, ds⟩
    case' cons =>
      have ht := hp d rfl
      unfold PairSymbol at ht
      obtain ⟨h0, h1, h2⟩ := pair_ne (d := d) hb
      simp only [List.contains_iff_mem, ht, Bool.or_eq_true, beq_iff_eq, h0, h1, h2, or_self, ↓reduceIte]
    all_goals
      unfold lastToken punctuation opChar oper
      simp only [guard]
      split <;> first | rfl | split <;> rfl

private theorem number_first {xs rest n} (h : NumberSyntax xs rest n) :
    ∃ c cs, xs = c :: cs ∧ c.isDigit := by
  cases h with
  | prefixed => exact ⟨_, _, rfl, rfl⟩
  | dec hn hv he _ =>
    cases xs with
    | nil => contradiction
    | cons c cs => exact ⟨_, _, rfl, List.all_eq_true.mp (decimal_run.mp ⟨hv, he⟩).1.1 c (by simp)⟩

private abbrev readAtom : List Char → Option (Kind × List Char × List Char)
  | [] => none
  | c :: cs => simpleToken c cs

private theorem atom_read {xs rest k} (h : Atom xs rest k) :
    readAtom (xs ++ rest) = some (k, xs, rest) := by
  cases h with
  | ident hv he =>
    obtain ⟨c, cs, rfl, hc, ht⟩ := hv
    change initial c = true at hc
    obtain ⟨hl, hr⟩ := run_split (show Run continuation cs rest from ⟨ht, he⟩)
    simp only [List.cons_append, readAtom, simpleToken, hc, ↓reduceIte, hl, hr]; rfl
  | tyvar hv he | nvar hv he =>
    obtain ⟨hl, hr⟩ := run_split (ident_run hv he)
    obtain ⟨c, cs, rfl, hc, _⟩ := hv
    change initial c = true at hc
    have hv : c ≠ '\'' := by rintro rfl; contradiction
    simp only [List.cons_append] at hl hr
    simp [readAtom, simpleToken, show initial '\'' = false from rfl, guard, hc, hv, hl, hr]
  | num hn =>
    obtain ⟨c, cs, rfl, hc⟩ := number_first hn
    have hi : initial c = false := by
      simp [initial, Char.isAlpha, Char.isLower, Char.isUpper, Char.isDigit, UInt32.le_iff_toNat_le] at *
      grind
    have hr := number_read hn
    simp only [List.cons_append] at hr
    simp only [List.cons_append, readAtom, simpleToken, hi, hc, Bool.false_eq_true, ↓reduceIte, hr]; rfl
  | @escaped xs _ hn hv =>
    obtain ⟨hl, hr⟩ := run_split hv
    change List.takeWhile (fun x => !ws x && x != '\n') (xs ++ rest) = xs at hl
    change List.dropWhile (fun x => !ws x && x != '\n') (xs ++ rest) = rest at hr
    simp [readAtom, simpleToken, show initial '\\' = false from rfl, hl, hr, hn]
    simpa using latin xs
  | @pair c d _ hp =>
    have hc := pair_head hp
    have ho : OtherHead c ∧ c ≠ '\\' := by
      simp at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold OtherHead <;> decide
    obtain ⟨⟨hi, hd, ha, _⟩, hb⟩ := ho
    unfold PairSymbol at hp
    simp only [List.cons_append, List.nil_append, readAtom, simpleToken, hi, hd, Bool.and_eq_true, beq_iff_eq,
      ha, hb, false_and, Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem, hp]; rfl
  | @bit b => cases b <;> rfl
  | @char xs n _ hc =>
    have hr := char_read hc rest
    simp [readAtom, simpleToken, show initial '#' = false from rfl, hr, List.take_add]
  | @punct c _ hc hp hs =>
    simpa [lastToken, hc] using last_read (head_other (.inr hc)) hp hs
  | @symbolic c xs _ hc hn hp hm =>
    have hs : c ≠ '\\' := by rintro rfl; simp [opChar] at hc
    simpa [lastToken, hc, hn, (run_split hm).1, (run_split hm).2] using
      last_read (head_other (.inl hc)) hp (fun he => (hs he).elim)
private theorem word_spells (s : String) : Spelling (word s) s.toList := by
  have sym (x : String) : Spelling (.sym x) x.toList := by
    simpa using Spelling.sym x.toList
  unfold word
  split <;> first | apply sym | exact Spelling.bool _ | skip
  split
  · apply sym
  · simpa using Spelling.name s.toList

private theorem decimal_digits (xs : List Char) (h : xs.all Char.isDigit = true) :
    digits 10 xs = xs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0 := by
  unfold digits
  generalize 0 = a
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, digit, h.1, ↓reduceIte]
    exact ih h.2 _

private theorem atom_ne {xs rest k} (h : Atom xs rest k) : xs ≠ [] := by
  cases h <;> try simp
  · obtain ⟨_, _, rfl, _⟩ := ‹VariableText _›; simp
  · obtain ⟨_, _, rfl, _⟩ := number_first ‹NumberSyntax ..›; simp

private theorem number_spells {xs rest n} (h : NumberSyntax xs rest n) :
    Spelling (.literal (.num (String.ofList xs) n)) xs := by
  apply Spelling.num
  intro ha
  cases h with
  | dec _ hv he _ => rw [(decimal_run.mp ⟨hv, he⟩).2]; exact decimal_digits xs ha
  | @prefixed b ds _ _ hn hv _ =>
    have hd := List.all_eq_true.mp ha b (by simp)
    have hr : radix b = 0 := by
      have hb : b.toLower = b := by
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
        simp only [Char.toLower, dite_eq_right (show ¬ (b.val ≥ 'A'.val ∧ b.val ≤ 'Z'.val) by
          intro hh
          exact (by decide : ¬ ('A'.val ≤ '9'.val)) (UInt32.le_trans hh.1 hd.2))]
      unfold radix; rw [hb]; split <;> first | rfl | contradiction
    rw [hr] at hv
    cases hv <;> first | contradiction | omega

private theorem atom_spells {xs rest k} (h : Atom xs rest k) : Spelling k xs := by
  cases h with
  | ident => simpa using word_spells (String.ofList xs)
  | tyvar hv _ => exact .tyvar hv
  | nvar hv _ => exact .nvar hv
  | num hv => exact number_spells hv
  | escaped => rw [← latin]; exact .escaped _
  | bit => exact .bit _
  | char hv => exact .char hv
  | pair | punct => exact .sym _
  | symbolic => split <;> first | exact .name _ | exact .sym _

private theorem initial_ordinary (p : Position) {c cs} (h : initial c || c.isDigit) : Ordinary p c cs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, eq⟩; simp at eq; cases eq.1; contradiction
  · simp [horizontal]; constructor <;> rintro rfl <;> contradiction
  all_goals rintro rfl; contradiction

theorem ident (p : Position) {xs rest} (h : VariableText xs) (he : rest.head?.any identChar = false) :
    Lexical p xs rest (word (String.ofList xs)) := by
  have ha := Atom.ident h he
  obtain ⟨c, cs, rfl, hi, _⟩ := h
  exact .atom (initial_ordinary p (by rw [Bool.or_eq_true]; exact .inl hi)) ha

theorem numeric (p : Position) {xs rest n} (h : NumberSyntax xs rest n) :
    Lexical p xs rest (.literal (.num (String.ofList xs) n)) := by
  obtain ⟨c, cs, rfl, hc⟩ := number_first h
  exact .atom (initial_ordinary p (by rw [Bool.or_eq_true]; exact .inr hc)) (.num h)

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
