module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Scan.Operational.Defs
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem scan_eq {accepts : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ accepts c) {chars : List Char} {flag : Bool}
    (ran : ScalarScans accepts chars flag) : chars.all test = flag := by
  induction ran with
  | done => rfl
  | @rejected c rest rejected =>
    have fails : test c = false := Bool.eq_false_iff.mpr fun hits => rejected ((reflects c).mp hits)
    simp [List.all_cons, fails]
  | @accepted c rest flag accepted _ ih =>
    simp [List.all_cons, (reflects c).mpr accepted, ih]

private theorem scans_all {accepts : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ accepts c) (chars : List Char) :
    ScalarScans accepts chars (chars.all test) := by
  induction chars with
  | nil => exact .done
  | cons c rest ih =>
    cases checked : test c with
    | true => simpa [List.all_cons, checked] using ScalarScans.accepted ((reflects c).mp checked) ih
    | false =>
      have rejected : ¬ accepts c := by simp [← reflects c, checked]
      simpa [List.all_cons, checked] using ScalarScans.rejected (rest := rest) rejected

theorem scalarScans_iff_all {accepts : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ accepts c) (chars : List Char) (flag : Bool) :
    ScalarScans accepts chars flag ↔ chars.all test = flag :=
  ⟨scan_eq reflects, fun eq => eq ▸ scans_all reflects chars⟩

theorem stringScalarTests_iff_scanStringScalars {accepts : Char → Prop} {test : Char → Bool}
    (reflects : ∀ c, test c = true ↔ accepts c) (state : State) (text : String) (out : Outcome Value) :
    StringScalarTests accepts state text out ↔ .ok (.scalar (.bool (scanStringScalars test text))) state = out := by
  constructor
  · intro ran
    cases ran with
    | empty isEmpty => simp [isEmpty, scanStringScalars]
    | scanned nonempty scan =>
      simp [scanStringScalars, String.isEmpty_eq_false_iff.mpr nonempty, scan_eq reflects scan]
  · intro eq
    subst out
    by_cases empty : text = ""
    · subst text
      exact .empty rfl
    · unfold scanStringScalars
      rw [String.isEmpty_eq_false_iff.mpr empty, String.all_bool_eq]
      exact .scanned empty (scans_all reflects text.toList)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
