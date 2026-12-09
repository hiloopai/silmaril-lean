module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringStrip.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem edge_eq {removable : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ removable c) {chars result : List Char}
    (ran : ScalarTrims removable chars result) : chars.dropWhile test = result := by
  induction ran with
  | empty => rfl
  | stop keep => exact List.dropWhile_cons_of_neg (fun h => keep ((reflects _).mp h))
  | discard remove _ ih => rw [List.dropWhile_cons_of_pos ((reflects _).mpr remove), ih]

private theorem edge_run {removable : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ removable c) (chars : List Char) :
    ScalarTrims removable chars (chars.dropWhile test) := by
  induction chars with
  | nil => exact .empty
  | cons c rest ih =>
    cases checked : test c with
    | false =>
      have absent : ¬ test c = true := by simp [checked]
      rw [List.dropWhile_cons_of_neg absent]
      exact .stop (fun removed => absent ((reflects c).mpr removed))
    | true =>
      rw [List.dropWhile_cons_of_pos checked]
      exact .discard ((reflects c).mp checked) ih

private theorem chars_eq {removable : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ removable c) {kind : StringStrip} {chars result : List Char}
    (ran : StrippedChars removable kind chars result) : stripChars kind test chars = result := by
  cases ran with
  | left leading => exact edge_eq reflects leading
  | right trailing => exact congrArg List.reverse (edge_eq reflects trailing)
  | both leading trailing => rw [stripChars, edge_eq reflects leading, edge_eq reflects trailing]

private theorem chars_run {removable : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ removable c) (kind : StringStrip) (chars : List Char) :
    StrippedChars removable kind chars (stripChars kind test chars) := by
  cases kind with
  | left => exact .left (edge_run reflects chars)
  | right => exact .right (edge_run reflects chars.reverse)
  | both => exact .both (edge_run reflects chars) (edge_run reflects (chars.dropWhile test).reverse)

private theorem space_reflects (c : Char) : decide (IsSplitSpace c) = true ↔ IsSplitSpace c :=
  iff_of_eq decide_eq_true_eq

private theorem cutset_reflects (cutset : String) (c : Char) :
    cutset.toList.contains c = true ↔ c ∈ cutset.toList :=
  List.contains_iff_mem

private theorem strip_eq {state : State} {kind : StringStrip} {receiver : String}
    {cutset : Option Value} {out : Outcome Value} (ran : StringStrips state kind receiver cutset out) :
    stringStripAt kind receiver cutset state = out := by
  cases ran with
  | omitted ran | emptyCutset ran =>
    simp only [stringStripAt, stringStripQuery, stripText, ite_true, chars_eq space_reflects ran]
    rfl
  | @explicit cutset result nonempty ran =>
    simp only [stringStripAt, stringStripQuery, stripText, ite_eq_right nonempty,
      chars_eq (cutset_reflects cutset) ran]
    rfl
  | @badType value invalid =>
    cases value <;> first | exact (invalid _ rfl).elim | rfl

private theorem strips_total (state : State) (kind : StringStrip) (receiver : String)
    (cutset : Option Value) : ∃ out, StringStrips state kind receiver cutset out := by
  cases cutset with
  | none => exact ⟨_, .omitted (chars_run space_reflects kind receiver.toList)⟩
  | some cutset =>
    cases cutset with
    | string text =>
      by_cases empty : text = ""
      · subst text
        exact ⟨_, .emptyCutset (chars_run space_reflects kind receiver.toList)⟩
      · exact ⟨_, .explicit empty (chars_run (cutset_reflects text) kind receiver.toList)⟩
    | _ => exact ⟨_, .badType (by intro _ eq; cases eq)⟩

theorem stringStrips_iff_stringStripAt (state : State) (kind : StringStrip) (receiver : String)
    (cutset : Option Value) (out : Outcome Value) :
    StringStrips state kind receiver cutset out ↔ stringStripAt kind receiver cutset state = out := by
  constructor
  · exact strip_eq
  · intro eq
    obtain ⟨_, ran⟩ := strips_total state kind receiver cutset
    exact ((strip_eq ran).symm.trans eq) ▸ ran

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
