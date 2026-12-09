module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Operational.Defs
import Init.Data.String.Lemmas.Pattern.Find.Pred
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter.Scan
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem case_wellFormed : unicodeCaseRanges.WellFormed 0 0x110000 := by decide

theorem caseScalarMask_eq_iff (c : Char) (mask : UInt8) :
    caseScalarMask c = mask ↔ ReadsCaseMask c mask := by
  simp only [caseScalarMask, ReadsCaseMask, ← lookup_eq_some_iff_hasLabel case_wellFormed]
  cases unicodeCaseRanges.lookup c.toNat with
  | none => simp [eq_comm]
  | some _ => simp

private theorem caseMaskTest_iff (c : Char) (test : UInt8 → Bool) :
    test (caseScalarMask c) = true ↔ ∃ mask, ReadsCaseMask c mask ∧ test mask = true := by
  constructor
  · intro hit
    exact ⟨_, (caseScalarMask_eq_iff c _).mp rfl, hit⟩
  · rintro ⟨mask, reads, hit⟩
    rw [(caseScalarMask_eq_iff c mask).mpr reads]
    exact hit

private theorem containsCased_iff (text : String) :
    text.contains (fun c => caseMaskIsCased (caseScalarMask c)) = true ↔
      ∃ c ∈ text.toList, FoldCased c := by
  simp only [String.contains_bool_eq, List.any_eq_true, FoldCased, caseMaskTest_iff]

private theorem stable_eq {upper : Bool} {text : String} {flag : Bool}
    (ran : StableCaseScans upper text.toList flag) : stringStableCase upper text = flag := by
  have reflects (c : Char) :
      caseMaskStable upper (caseScalarMask c) = true ↔ StableCaseScalar upper c :=
    caseMaskTest_iff c (caseMaskStable upper)
  cases ran with
  | uncased absent =>
    have rejected := Bool.eq_false_iff.mpr fun hit => absent ((containsCased_iff text).mp hit)
    simp [stringStableCase, rejected]
  | checked present scan =>
    have unchanged := (scalarScans_iff_all reflects ..).mp scan
    simp [stringStableCase, (containsCased_iff text).mpr present, String.all_bool_eq, unchanged]

private theorem stable_scans (upper : Bool) (text : String) :
    StableCaseScans upper text.toList (stringStableCase upper text) := by
  by_cases present : ∃ c ∈ text.toList, FoldCased c
  · have reflects (c : Char) :
        caseMaskStable upper (caseScalarMask c) = true ↔ StableCaseScalar upper c :=
      caseMaskTest_iff c (caseMaskStable upper)
    have scan := (scalarScans_iff_all reflects text.toList _).mpr rfl
    simpa [stringStableCase, (containsCased_iff text).mpr present, String.all_bool_eq] using
      StableCaseScans.checked present scan
  · have rejected := Bool.eq_false_iff.mpr fun hit => present ((containsCased_iff text).mp hit)
    simpa [stringStableCase, rejected] using StableCaseScans.uncased (upper := upper) present

private theorem readsTitle_iff (c : Char) (role : TitleScalar) :
    caseMaskTitle (caseScalarMask c) = role ↔ ReadsTitleScalar c role := by
  constructor
  · intro reaches
    exact ⟨_, (caseScalarMask_eq_iff c _).mp rfl, reaches⟩
  · rintro ⟨mask, reads, reaches⟩
    rw [(caseScalarMask_eq_iff c mask).mpr reads]
    exact reaches

private theorem title_eq {seen previous flag : Bool} {chars : List Char}
    (ran : TitleScans seen previous chars flag) : titleScan seen previous chars = flag := by
  induction ran with
  | done => rfl
  | boundary reads _ ih | starter reads _ ih | lowercase reads _ ih =>
    simp [titleScan, (readsTitle_iff ..).mpr reads, ih]
  | extraStarter reads | leadingLowercase reads | otherUppercase reads =>
    simp [titleScan, (readsTitle_iff ..).mpr reads]

private theorem title_scans (seen previous : Bool) (chars : List Char) :
    TitleScans seen previous chars (titleScan seen previous chars) := by
  induction chars generalizing seen previous with
  | nil => exact .done
  | cons c rest ih =>
    have reads := (readsTitle_iff c _).mp rfl
    cases role : caseMaskTitle (caseScalarMask c) with
    | boundary =>
      rw [role] at reads
      simpa [titleScan, role] using TitleScans.boundary (previous := previous) reads (ih seen false)
    | starter =>
      rw [role] at reads
      cases previous
      · simpa [titleScan, role] using TitleScans.starter (seen := seen) reads (ih true true)
      · simpa [titleScan, role] using TitleScans.extraStarter (seen := seen) (rest := rest) reads
    | lowercase =>
      rw [role] at reads
      cases previous
      · simpa [titleScan, role] using TitleScans.leadingLowercase (seen := seen) (rest := rest) reads
      · simpa [titleScan, role] using TitleScans.lowercase (seen := seen) reads (ih true true)
    | otherUppercase =>
      rw [role] at reads
      simpa [titleScan, role] using
        TitleScans.otherUppercase (seen := seen) (previous := previous) (rest := rest) reads

theorem stringCaseTests_iff_stringCasePredicate (kind : StringCasePredicate) (state : State)
    (text : String) (out : Outcome Value) : StringCaseTests state text kind out ↔
      .ok (.scalar (.bool (stringCasePredicate kind text))) state = out := by
  constructor
  · intro ran
    cases ran with
    | lower scan | upper scan => simp [stringCasePredicate, stable_eq scan]
    | title scan => simp [stringCasePredicate, title_eq scan]
  · intro equal
    subst out
    cases kind with
    | lower => exact .lower (stable_scans false text)
    | upper => exact .upper (stable_scans true text)
    | title => exact .title (title_scans false false text.toList)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
