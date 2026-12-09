module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Wasm.Text.ValuesExamplesLemmas
import Mathlib.Tactic.IntervalCases
import all Init.Data.Repr

@[expose] public section

/-! # Totality of canonical WAT syntax: numerals, keywords and types -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-! ## Output predicates -/


/-- Keywords that print as one token and do not open an annotation. -/
def KwOK (s : String) : Prop :=
  s.toList ≠ [] ∧ (∀ c ∈ s.toList, IsIdChar c) ∧ s.toList.head? ≠ some '$' ∧
    s.toList.head? ≠ some '@'

instance (s : String) : Decidable (KwOK s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem kw_printable {s : String} (h : KwOK s) : WatPrintable (K s) := by
  refine .atom ⟨h.1, h.2.1, ?_⟩
  rintro ⟨hd, -⟩
  exact h.2.2.1 hd

theorem list_printable {s : String} {xs : List Text.SExp} (h : KwOK s)
    (hxs : ∀ x ∈ xs, WatPrintable x) : WatPrintable (L (K s :: xs)) := by
  refine .list ?_ ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact kw_printable h
    · exact hxs x hx
  · intro t ht
    simp only [List.head?_cons, Option.some.injEq] at ht
    cases ht
    exact h.2.2.2

theorem mapM_out {α β : Type} {f : α → Option β} {P : β → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = some y ∧ P y) →
      ∃ ys, xs.mapM f = some ys ∧ ∀ y ∈ ys, P y
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy, py⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys, pys⟩ := mapM_out (xs := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, by simp [List.mapM_cons, hy, hys], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact py
    · exact pys z hz

/-! ## Decimal numerals -/

theorem digitChar_dec {d : Nat} (h : d < 10) :
    ValuesExamples.isDec d.digitChar = true ∧ ValuesExamples.decVal d.digitChar = d := by
  interval_cases d <;> simp [Nat.digitChar, ValuesExamples.isDec, ValuesExamples.decVal]

theorem digits_toDigits (n : Nat) :
    ValuesExamples.Digits 10 ValuesExamples.isDec ValuesExamples.decVal (Nat.toDigits 10 n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases h : n < 10
    · simp only [h, ↓reduceIte]
      have := digitChar_dec h
      have e := ValuesExamples.Digits.one (rad := 10) (val := ValuesExamples.decVal) this.1
      rwa [this.2] at e
    · simp only [h, ↓reduceIte]
      have h10 : n % 10 < 10 := Nat.mod_lt _ (by decide)
      have := digitChar_dec h10
      have e := ValuesExamples.Digits.snoc (ih (n / 10) (by omega)) this.1
      rw [this.2] at e
      have : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
      rwa [this] at e

theorem toString_toList (n : Nat) : (toString n).toList = Nat.toDigits 10 n := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]

theorem mem_unCands {N n : Nat} (h : n < 2 ^ N) :
    n ∈ ValuesExamples.unCands N (toString n).toList := by
  rw [← ValuesExamples.un_iff]
  refine ⟨Or.inl ?_, h⟩
  rw [ValuesExamples.num_digits, toString_toList]
  exact digits_toDigits n

theorem digit_idChar {c : Char} (h : c.isDigit = true) : IsIdChar c := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Or.inl ⟨h.1, h.2⟩

theorem numeral_kwOK (n : Nat) : KwOK (toString n) := by
  have hd : ∀ c ∈ (toString n).toList, c.isDigit = true := by
    rw [toString_toList]
    exact fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  refine ⟨by rw [toString_toList]; exact Nat.toDigits_ne_nil, fun c hc => digit_idChar (hd c hc),
    ?_, ?_⟩ <;>
  · intro e
    have := hd _ (List.mem_of_head? e)
    simp [Char.isDigit] at this

theorem unsignedSyntax?_ok {width n : Nat} (h : n < 2 ^ width) :
    unsignedSyntax? width n = some (K (toString n)) := by
  simp only [unsignedSyntax?]
  rw [ite_eq_left (mem_unCands h)]

theorem unsignedSyntax?_out {width n : Nat} (h : n < 2 ^ width) : Out (unsignedSyntax? width n) :=
  ⟨_, unsignedSyntax?_ok h, kw_printable (numeral_kwOK n)⟩

theorem indexSyntax?_out {k : IndexKind} (i : Wasm.Idx k) : Out (indexSyntax? i) :=
  unsignedSyntax?_out (width := 32) i.value.isLt

theorem bitsSyntax?_out {width : Nat} (b : BitVec width) : Out (bitsSyntax? b) := by
  refine ⟨K (toString b.toNat), ?_, kw_printable (numeral_kwOK _)⟩
  have : b ∈ ValuesExamples.inCands width (toString b.toNat).toList := by
    unfold ValuesExamples.inCands
    exact List.mem_append_left _ (List.mem_map.mpr ⟨b.toNat, mem_unCands b.isLt, by simp⟩)
  simp only [bitsSyntax?]
  rw [ite_eq_left this]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
