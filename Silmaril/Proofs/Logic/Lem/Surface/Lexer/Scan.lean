module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Runs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Quoted
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Trivia
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Atoms

/-! # Existence and uniqueness of grammatical scanner results -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

private theorem lexical_ne {p xs rest k} (h : Lexical p xs rest k) : xs ≠ [] := by
  cases h <;> simp

private theorem directive_length {p cs q rest} (h : Directive p cs q rest) : rest.length ≤ cs.length := by
  cases h; simp; omega

theorem grammar_total (p : Position) (g : Gap) (cs : List Char) : ∃ r, ScanSyntax p g cs r := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs p g with
  | ind n ih =>
    have emit {xs rest k} (he : cs = xs ++ rest) (hl : Lexical p xs rest k) : ∃ r, ScanSyntax p g cs r := by
      have hx := List.length_pos_iff.mpr (lexical_ne hl)
      obtain ⟨r, hr⟩ := ih _ (by rw [he, List.length_append] at hn; omega) (after p xs) .adjacent rest rfl
      rw [he]; exact ⟨_, .token hl hr⟩
    cases cs with
    | nil => exact ⟨_, .eof⟩
    | cons c cs =>
      by_cases hc : ['(', '*'] <+: c :: cs
      · obtain ⟨ds, he⟩ := hc
        cases he
        obtain ⟨xs, rest, m, rfl, hb, hm⟩ := balance_sound p p 1 ds (by decide)
        cases m with
        | zero =>
          have lt : rest.length < n := by simp at hn; omega
          obtain ⟨_, hr⟩ := ih _ lt (after p ('(' :: '*' :: xs)) .other rest rfl
          exact ⟨_, .comment (xs := xs) hb hr⟩
        | succ m =>
          have : rest = [] := by simpa using hm
          subst rest
          rw [List.append_nil]
          exact ⟨_, .fault (.comment hb)⟩
      by_cases hw : (horizontal c || c == '\n') = true
      · obtain ⟨_, hr⟩ := ih _ (by simp at hn; omega) (after p [c])
          (if g == .adjacent && c == ' ' then .space else .other) cs rfl
        exact ⟨_, .whitespace hw hr⟩
      by_cases hd : c = '#' ∧ ∃ q rest, Directive p cs q rest
      · obtain ⟨rfl, q, rest, he⟩ := hd
        by_cases h : q.line ≤ maxOCamlInt
        · have lt : rest.length < n := by have := directive_length he; simp at hn; omega
          obtain ⟨_, hr⟩ := ih _ lt q .adjacent rest rfl
          exact ⟨_, .directive he h hr⟩
        · exact ⟨_, .fault (.overflow he (by omega))⟩
      by_cases hs : c = '"'
      · subst c
        obtain ⟨xs, ys, bs, tail, rfl, hb, stop⟩ := splits cs
        rcases stop with hs|he
        · cases tail with
          | nil => contradiction
          | cons d rest =>
            cases Option.some.inj hs
            by_cases hv : bs.toByteArray.IsValidUTF8
            · let s := String.fromUTF8 bs.toByteArray hv
              have hh : Literal.stringBytes s = bs := by simp [s, Literal.stringBytes]
              exact emit (rest := rest) (by simp) (.string (text := s) (hh.symm ▸ hb))
            · exact ⟨_, .fault (.utf8 hb hv)⟩
        · obtain ⟨_, hf⟩ := he p (after p ('"' :: xs))
          exact ⟨_, .fault (.string hb hf)⟩
      by_cases hb : c = '`'
      · subst c
        have hr := run_max backendChar cs
        have he := List.takeWhile_append_dropWhile (p := backendChar) (l := cs)
        generalize cs.takeWhile backendChar = xs, cs.dropWhile backendChar = tail at *
        subst cs
        by_cases hv : tail.head? = some '`'
        · cases tail with
          | nil => contradiction
          | cons d rest =>
            cases Option.some.inj hv
            exact emit (rest := rest) (by simp) (.backend hr.1)
        · exact ⟨_, .fault (.backend hr hv)⟩
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hw
      have ho : Ordinary p c cs := ⟨hc, Bool.eq_false_iff.mpr hw.1, hw.2, hs, hb, fun ha he => hd ⟨ha, he⟩⟩
      by_cases he : ∃ xs rest k, c :: cs = xs ++ rest ∧ Atom xs rest k
      · obtain ⟨xs, rest, k, eq, ha⟩ := he
        cases xs with
        | nil => exact (atom_ne ha rfl).elim
        | cons d ds =>
          cases eq
          exact emit rfl (.atom ho ha)
      · exact ⟨_, .fault (.invalid ho he)⟩

private theorem ordinary_scan {p c cs} (h : Ordinary p c cs) (g : Gap) (acc : Array Token) (n : Nat) :
    scan p g acc (n + 1) (c :: cs) =
      match simpleToken c cs with
      | some (k, xs, rest) => scan (after p xs) .adjacent (acc.push ⟨k, ⟨p, after p xs⟩, g⟩) n rest
      | none => .error ⟨⟨p, after p [c]⟩, s!"invalid Lem token starting with {repr c}"⟩ := by
  obtain ⟨hc, hw, hl, hs, hb, hd⟩ := h
  change ws c = false at hw
  rw [scan]
  · simp only [hw, Bool.false_or, beq_iff_eq, hl, hs, hb, ↓reduceIte, after_by]
    by_cases he : c = '#'
    · have hv : lineDirective p cs = none := by
        cases hv : lineDirective p cs with
        | none => rfl
        | some pair => obtain ⟨q, rest⟩ := pair; exact (hd he ⟨_, _, directive_sound hv⟩).elim
      simp only [ite_eq_left he, hv]
      cases simpleToken c cs <;> rfl
    · simp only [ite_eq_right he]
      cases simpleToken c cs <;> rfl
  · rintro ds rfl he; exact hc ⟨ds, by simp [he]⟩

private theorem backend_scan {xs tail} (h : Run backendChar xs tail) (p : Position)
    (g : Gap) (acc : Array Token) (n : Nat) :
    scan p g acc (n + 1) ('`' :: xs ++ tail) =
      match (generalizing := false) tail with
      | '`' :: rest =>
        let q := after p ('`' :: xs ++ ['`'])
        scan q .adjacent (acc.push ⟨.backend (String.ofList xs), ⟨p, q⟩, g⟩) n rest
      | _ => .error ⟨⟨p, after p ('`' :: xs)⟩, "unterminated backend name"⟩ := by
  obtain ⟨hl, hr⟩ := run_split h
  unfold backendChar at hl hr
  rw [List.cons_append, scan]
  · simp [ws, hl, hr, after_by, advanceBy, bind, Except.bind, throw]
    split
    · rfl
    · rename_i hn; symm; split
      · exact (hn _ rfl).elim
      · rfl
  · simp

private theorem lexical_read {p xs rest k} (h : Lexical p xs rest k)
    (g : Gap) (acc : Array Token) (n : Nat) (hn : (xs ++ rest).length ≤ n + 1) :
    scan p g acc (n + 1) (xs ++ rest) =
      scan (after p xs) .adjacent (acc.push ⟨k, ⟨p, after p xs⟩, g⟩) n rest := by
  cases h with
  | atom ho ha =>
    have he := atom_read ha
    simp only [List.cons_append, readAtom] at he
    rw [List.cons_append, ordinary_scan ho, he]
  | @backend xs _ he =>
    have hv := backend_scan (show Run backendChar xs ('`' :: rest) from ⟨he, rfl⟩) p g acc n
    simpa only [List.append_assoc, List.singleton_append] using hv
  | @string xs ys text _ hb =>
    have he := closed_string hb p rest n (by simp at hn; omega)
    simp [Literal.stringBytes, String.fromUTF8?, text.isValidUTF8] at he
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [scan]
    · simp [ws, he, bind, Except.bind]
    · simp

private theorem fault_read {p cs d} (h : Fault p cs d) (g : Gap) (acc : Array Token)
    (n : Nat) (hn : cs.length ≤ n + 1) : scan p g acc (n + 1) cs = .error d := by
  cases h with
  | comment hb =>
    have he := balance_read hb p (advanceBy p ['(', '*']) (by decide) (.inr rfl)
    simp only [List.append_nil, Nat.succ_ne_zero, ↓reduceIte, advance_pair] at he
    rw [scan, he, after_by]; rfl
  | overflow hd hl =>
    rw [scan]
    · simp [ws, directive_read hd, hl, after_by]; rfl
    · simp
  | string hb hd =>
    have he := broken_string hb hd n (by simp at hn ⊢; omega)
    rw [List.cons_append, scan]
    · simp [ws, he]; rfl
    · simp
  | @utf8 xs ys bs rest hb hv =>
    have he := closed_string hb p rest n (by simp at hn; omega)
    simp only [String.fromUTF8?, hv, ↓reduceDIte] at he
    rw [List.cons_append, scan]
    · simp [ws, he]; rfl
    · simp
  | backend hr ht =>
    rw [backend_scan hr]
    split <;> first | contradiction | rfl
  | @invalid c cs ho ha =>
    rw [ordinary_scan ho]
    cases he : simpleToken c cs with
    | none => rfl
    | some v =>
      obtain ⟨k, xs, rest⟩ := v
      exact (ha ⟨xs, rest, k, (atom_sound he).1.symm, (atom_sound he).2⟩).elim

private theorem scan_read {p g cs r} (h : ScanSyntax p g cs r) (acc : Array Token)
    (n : Nat) (hn : cs.length ≤ n) :
    scan p g acc n cs = r.map (fun ts => (acc.toList ++ ts).toArray) := by
  induction h generalizing acc n with
  | eof => simp [scan, Except.map, ← Array.toList_push]
  | @whitespace p g c cs r hw _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      change (ws c || c == '\n') = true at hw
      rw [scan]
      · simp only [hw, ↓reduceIte]
        rw [after_by] at ih
        exact ih _ _ (by simpa using hn)
      · rintro _ rfl _; contradiction
  | @comment p g xs rest r hb _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have he := balance_read hb p (advanceBy p ['(', '*']) (by decide) (.inl rfl)
      simp only [↓reduceIte, advance_pair] at he
      simp only [List.cons_append]
      rw [scan, he]
      rw [after_by] at ih
      exact ih _ _ (by simp at hn; omega)
  | directive hd hl _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [scan]
      · simp [ws, directive_read hd, Nat.not_lt.mpr hl]
        exact ih _ _ (by have := directive_length hd; simp at hn; omega)
      · simp
  | @token p g xs rest k r hl _ ih =>
    have hv := List.length_pos_iff.mpr (lexical_ne hl)
    cases n with
    | zero => simp only [List.length_append] at hn; omega
    | succ n =>
      rw [lexical_read hl g acc n hn, ih _ _ (by simp only [List.length_append] at hn; omega)]
      cases r <;> simp [Except.map]
  | fault hd =>
    cases n with
    | zero => cases hd <;> simp at hn
    | succ n => exact fault_read hd _ _ _ hn

private theorem scan_iff (p : Position) (g : Gap) (cs : List Char) {n : Nat} (hn : cs.length ≤ n)
    (r : Except Diagnostic (Array Token)) :
    scan p g #[] n cs = r ↔ ScanSyntax p g cs (r.map Array.toList) := by
  constructor
  · intro he
    obtain ⟨t, ht⟩ := grammar_total p g cs
    rw [scan_read ht _ _ hn] at he
    subst r
    cases t <;> simpa [Except.map] using ht
  · intro ht
    rw [scan_read ht _ _ hn]
    cases r <;> simp [Except.map]

theorem tokenize_iff {filename source r} :
    tokenize filename source = r ↔ ScanSyntax {file := filename} .adjacent source.toList (r.map Array.toList) :=
  scan_iff _ _ _ (by simpa [byteSize] using length_le_size source.toList) r

theorem unique {p g cs r s} (h : ScanSyntax p g cs r) (hs : ScanSyntax p g cs s) : r = s := by
  have he := (scan_read h #[] _ (Nat.le_refl _)).symm.trans (scan_read hs #[] _ (Nat.le_refl _))
  cases r <;> cases s <;> simp_all [Except.map]

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
