module

public import Silmaril.Formats.TextDecoder.Pipeline.Defs
public import Silmaril.Formats.TextDecoder.String.Thms

/-! Proofs for `Silmaril.Formats.TextDecoder.Pipeline.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open Silmaril.Formats.TextDecoder

variable {α β τ : Type}

theorem concatOpt_map [Monoid τ] (d : β → Option τ) (r : α → β) (l : List α) :
    concatOpt d (l.map r) = concatOpt (d ∘ r) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, concatOpt, ih, Function.comp]

theorem concatOpt_eq_none_iff [Monoid τ] {d : α → Option τ} {l : List α} :
    concatOpt d l = none ↔ ∃ a ∈ l, d a = none := by
  induction l with
  | nil => simp [concatOpt]
  | cons a l ih =>
    simp only [concatOpt, List.mem_cons, exists_eq_or_imp]
    cases h : d a with
    | none => simp
    | some x =>
      simp only [Option.bind_some, Option.map_eq_none_iff, ih]
      simp

theorem concatOpt_some [Monoid τ] (d : α → τ) (l : List α) :
    concatOpt (fun a => some (d a)) l = some (concat d l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [concatOpt, ih, Option.bind_some, Option.map_some]
    rw [show a :: l = [a] ++ l from rfl, concat_append, concat_singleton]

theorem concatOpt_append [Monoid τ] (d : α → Option τ) (l l' : List α) :
    concatOpt d (l ++ l') =
      (concatOpt d l).bind fun x => (concatOpt d l').map (x * ·) := by
  induction l with
  | nil =>
    simp only [List.nil_append, concatOpt, Option.bind_some, one_mul]
    cases concatOpt d l' <;> rfl
  | cons a l ih =>
    simp only [List.cons_append, concatOpt, ih]
    cases d a with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases concatOpt d l with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.bind_some]
        cases concatOpt d l' with
        | none => rfl
        | some z => simp [mul_assoc]

theorem concatOpt_extends_of_lax [Monoid τ] {d : α → Option τ} {e : β → Option τ}
    {r : α → β} (h : Extends d (e ∘ r)) :
    Extends (concatOpt d) (fun l => concatOpt e (l.map r)) := by
  intro l
  induction l with
  | nil => intro x hx; exact hx
  | cons a l ih =>
    intro x hx
    simp only [concatOpt] at hx
    cases hd : d a with
    | none => rw [hd] at hx; cases hx
    | some y =>
      rw [hd, Option.bind_some] at hx
      cases hl : concatOpt d l with
      | none => rw [hl] at hx; cases hx
      | some z =>
        rw [hl, Option.map_some] at hx
        simp only [List.map_cons, concatOpt]
        have hz : concatOpt e (l.map r) = some z := ih z hl
        rw [show e (r a) = some y from h a y hd, Option.bind_some, hz, Option.map_some]
        exact hx

/-- Lax renamings do not commute with `concatOpt`: the identity renaming from
a rejecting to an accepting decoder. -/
theorem concatOpt_lax_not_natural :
    concatOpt (fun _ : Unit => (none : Option String)) [()] ≠
      concatOpt (fun _ : Unit => some "a") ([()].map id) := by
  simp [concatOpt]

theorem concat_singleton_eq_ofList (d : α → Char) (l : List α) :
    concat (fun a => String.singleton (d a)) l = String.ofList (l.map d) := by
  apply String.toList_inj.mp
  rw [toList_concat_string, String.toList_ofList]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons, ih]
    simp

theorem concat_utf8Char_eq_utf8 (d : α → Char) (l : List α) :
    (concat (fun a => utf8Char (d a)) l).toList = Unicode.utf8 (String.ofList (l.map d)) := by
  rw [toList_concat, Unicode.utf8_eq_flatMap, String.toList_ofList, List.flatMap_map]
  simp [utf8Char, List.flatMap]

end Silmaril.Proofs.Formats.TextDecoder
