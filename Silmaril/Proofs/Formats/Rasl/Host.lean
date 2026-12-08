module

public import Silmaril.Formats.Rasl.Host.Defs
public import Silmaril.Proofs.Formats.Rasl.Chars
public import Silmaril.Proofs.Formats.Rasl.Url

@[expose] public section

/-! AT Protocol handles as RASL hints. -/

namespace Silmaril.Proofs.Formats.Rasl.Host

open Silmaril.Formats.Atproto
open Silmaril.Formats.Rasl.Host
open Silmaril.Formats.Rasl.Url (asciiLower)

theorem asciiLower_eq_hyphen {c : Char} (h : asciiLower c = '-') : c = '-' := by
  by_cases small : c.toNat < 128
  · exact Silmaril.Proofs.Formats.Rasl.ascii_forall
      (P := fun c => asciiLower c = '-' → c = '-') (by decide) small h
  · unfold asciiLower at h
    split at h
    · rename_i up
      simp only [Bool.and_eq_true, decide_eq_true_eq] at up
      exact absurd (Nat.lt_of_le_of_lt (Char.le_def.mp up.2) (by decide)) small
    · exact h

theorem hyphens34_of_punycode {l : List Char} (h : isPunycodeLabel l = true) :
    hyphens34 l = true := by
  match l, h with
  | a :: b :: c :: d :: rest, h =>
    simp only [isPunycodeLabel, List.take, List.map_cons, List.map_nil, beq_iff_eq,
      List.cons.injEq, and_true] at h
    simp [hyphens34, asciiLower_eq_hyphen h.2.2.1, asciiLower_eq_hyphen h.2.2.2]
  | [], h | [_], h | [_, _], h | [_, _, _], h => simp [isPunycodeLabel] at h

theorem not_digit_of_alpha {c : Char} (h : isAlpha c = true) : isDigit c = false := by
  have small : c.toNat < 128 := by
    simp only [isAlpha, isLower, isUpper, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact Nat.lt_of_le_of_lt (Char.le_def.mp h) (by decide)
  exact Silmaril.Proofs.Formats.Rasl.ascii_forall
    (P := fun c => isAlpha c = true → isDigit c = false) (by decide) small h

/-- The last label of a handle starts with a letter, so it is neither an IPv4 part nor a number. -/
theorem lastAlpha {last : List Char} (h : startsAlpha last = true) :
    ipv4Part last = false ∧ last ≠ [] ∧ isNumberLabel last = false := by
  match last, h with
  | c :: rest, h =>
    have alpha : isAlpha c = true := h
    have digit := not_digit_of_alpha alpha
    have zero : c ≠ '0' := by rintro rfl; cases digit
    refine ⟨by simp [ipv4Part, digit], by simp, ?_⟩
    simp only [isNumberLabel, List.isEmpty_cons, Bool.not_false, List.all_cons, digit,
      Bool.false_and, Bool.and_false, Bool.false_or]
    split
    · rename_i x hex same; simp only [List.cons.injEq] at same; exact absurd same.1 zero
    · rfl

/-- **A handle is a hint** when no label has `-` in its third and fourth positions. The
condition matters: `ab--cd.bsky.social` is a valid handle and not a valid host string, since
`CheckHyphens` rejects it. -/
theorem verdict_handle {text : List Char} (handle : Handle.valid text = true)
    (hyphens : ∀ l ∈ text.splitOn '.', hyphens34 l = false) : verdict text = .valid := by
  simp only [Handle.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at handle
  obtain ⟨⟨short, chars⟩, ⟨two, labels⟩, alpha⟩ := handle
  rw [← Silmaril.Proofs.Formats.Rasl.Url.splitAll_eq_splitOn] at two labels alpha hyphens
  generalize hlabels : Silmaril.Formats.Rasl.Url.splitAll '.' text = ls at *
  obtain ⟨notIpv4, lastNonempty, notNumber⟩ := lastAlpha alpha
  have hlast : ls.getLast? = some (ls.getLastD []) := by
    cases ls with
    | nil => simp at two
    | cons l rest => simp [List.getLastD_eq_getLast?, List.getLast?_cons]
  have lastMem : ls.getLastD [] ∈ ls := List.mem_of_getLast? hlast
  have hint : text.all isHintChar = true :=
    List.all_eq_true.mpr fun c hc => by simp [isHintChar, chars c hc]
  have noTrailing : (ls.getLast? == some []) = false := by
    rw [hlast]; simpa using lastNonempty
  have ipv4 : validIpv4 text = false := by
    simp only [validIpv4, hlabels, Bool.and_eq_false_iff]
    right
    exact List.all_eq_false.mpr ⟨_, lastMem, by rw [notIpv4]; decide⟩
  have nonempty : text.isEmpty = false := by
    cases text with
    | nil => rw [← hlabels] at two; exact absurd two (by decide)
    | cons _ _ => rfl
  have labelsOk : ls.all labelOk = true := by
    refine List.all_eq_true.mpr fun l hl => ?_
    have h34 := hyphens l hl
    have puny : isPunycodeLabel l = false := by
      cases e : isPunycodeLabel l
      · rfl
      · rw [hyphens34_of_punycode e] at h34; cases h34
    simp [labelOk, puny, labels l hl, h34]
  have noPuny : ls.any isPunycodeLabel = false := by
    refine List.any_eq_false.mpr fun l hl e => ?_
    have := hyphens34_of_punycode e
    rw [hyphens l hl] at this; cases this
  have number : endsInNumber ls = false := by
    have notEmpty : (some (ls.getLastD []) == some []) = false := by simpa using lastNonempty
    unfold endsInNumber
    simp only [hlast, notEmpty, Bool.false_eq_true, ↓reduceIte]
    exact notNumber
  unfold verdict
  rw [hint]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · have := chars '[' (by simp)
    simp [isHostChar, isAlnum, isAlpha, isLower, isUpper, isDigit] at this
  · simp only [ipv4, Bool.false_eq_true, ↓reduceIte, domainVerdict, nonempty, hlabels,
      List.all_eq_true.mpr chars, Bool.not_true, Bool.or_false, noTrailing, labelsOk, number,
      noPuny]
    simp [Nat.not_lt.mpr short]

end Silmaril.Proofs.Formats.Rasl.Host
