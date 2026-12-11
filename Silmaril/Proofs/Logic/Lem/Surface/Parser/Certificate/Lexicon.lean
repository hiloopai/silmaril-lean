module

public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon.Defs

/-! # Terminal selection on arbitrary operator runs -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate

open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate Lexicon

private theorem fixed_tag {s t : String} (h : fixed.lookup s = some t) :
    symbolTag s = some t ∧ s.toList.head?.any (fun c => "!?~".contains c) = false := by
  have hs : (s,t) ∈ fixed := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]
  have hh : fixed.all (fun p => symbolTag p.1 == some p.2 &&
      !p.1.toList.head?.any (fun c => "!?~".contains c)) = true := by
    simp only [String.contains_char_eq]; decide +kernel
  simpa using List.all_eq_true.mp hh _ hs

private abbrev generic (c : Char) (xs : List Char) :=
  (families.find? (fun f => f.accepts c xs)).map Family.terminal

private theorem generic_tag {s : String} {c xs} (he : s.toList = c :: xs)
    (ho : opChar c) (hn : punctuation c = false) (ha : xs.all opChar)
    (hf : fixed.lookup s = none) (hx : "!?~".contains c = false) :
    ∃ t, Precedence.terminal? s = some t ∧ generic c xs = some (operatorTag t) := by
  have hp : s.toList.all opChar := by simp [he, ho, ha]
  have hc : s.toList.head?.any punctuation = false := by simp [he, hn]
  unfold Precedence.terminal?
  split <;> try solve | contradiction | simp [opChar] at hp | simp [punctuation] at hc
  have st : s ≠ "*" := by rintro rfl; contradiction
  have pl : s ≠ "+" := by rintro rfl; contradiction
  have at' : s ≠ "@" := by rintro rfl; contradiction
  have eq : s ≠ "=" := by rintro rfl; contradiction
  have ge : s ≠ ">=" := by rintro rfl; contradiction
  simp only [st, pl, at', eq, ge, he, ↓reduceIte]
  simp [opChar] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try solve | simp [punctuation] at hn | simp at hx
  all_goals simp [generic, families, Family.accepts, operatorTag]
  · cases xs with
    | nil => exact (st (String.toList_inj.mp he)).elim
    | cons a xs => by_cases h : a = '*' <;> simp [h, eq_comm]
  · have ne : xs ≠ ['='] := by intro e; rw [e] at he; exact ge (String.toList_inj.mp he)
    by_cases h : ['='] <+: xs <;> simp [h, ne]

theorem operator_tag {c xs} (ho : opChar c) (hn : punctuation c = false) (ha : xs.all opChar) :
    ∃ t, operator? c xs = some t ∧ tag (symbolicKind c xs) = some t := by
  cases hf : fixed.lookup (String.ofList (c :: xs)) with
  | some t =>
    obtain ⟨ht, hc⟩ := fixed_tag hf
    simp only [String.toList_ofList, List.head?_cons, Option.any_some] at hc
    exact ⟨t, by simp only [operator?, hf]; rfl, by simpa only [symbolicKind, hc, Bool.false_eq_true, ↓reduceIte, tag] using ht⟩
  | none =>
    cases hx : "!?~".contains c with
    | true =>
      refine ⟨"X", ?_, by simp [symbolicKind, hx, tag]⟩
      simp only [operator?, hf]
      simp at hx
      rcases hx with rfl|rfl|rfl <;> simp [families, Family.accepts]
    | false =>
      obtain ⟨t, ht, he⟩ := generic_tag String.toList_ofList ho hn ha hf hx
      refine ⟨operatorTag t, ?_, by simp only [symbolicKind, hx, Bool.false_eq_true, ↓reduceIte, tag, symbolTag, ht]⟩
      unfold operator?; rw [hf]; exact he

theorem tag_total {xs k} (h : TokenForm xs k) : (tag k).isSome := by
  cases h with
  | ident hv =>
    unfold identifierKind; split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    have hh : symbolWords.all (fun s => (symbolTag s).isSome) := by decide +kernel
    exact List.all_eq_true.mp hh _ ‹_›
  | @punct c hc =>
    have hh : ".,:;(){}[]\\".toList.all (fun c => (symbolTag (String.singleton c)).isSome) := by
      decide +kernel
    exact List.all_eq_true.mp hh _ (by simpa only [punctuation, String.contains_char_eq, decide_eq_true_eq] using hc)
  | pair hp =>
    have hh : ["~{",";;","::","[|","|]",".["].all (fun s => (symbolTag s).isSome) := by decide +kernel
    exact List.all_eq_true.mp hh _ hp
  | symbolic ho hn ha => obtain ⟨t, _, ht⟩ := operator_tag ho hn ha; simp [ht]
  | _ => rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
