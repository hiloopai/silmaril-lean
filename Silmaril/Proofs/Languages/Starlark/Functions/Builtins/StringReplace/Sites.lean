module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringReplace.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringPartition
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSearch.Count

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins

private theorem nonempty_eq {source old : ByteArray} (positive : 0 < old.size)
    {budget : Option Nat} {offset : Nat} {sites : List Nat}
    (ran : NonemptyReplacementSites source old budget offset sites) (seen : List Nat) :
    collectReplacementSites source old positive budget offset seen = seen.reverse ++ sites := by
  induction ran generalizing seen with
  | exhausted =>
    rw [collectReplacementSites, ite_eq_left rfl, List.append_nil]
  | pastEnd active past =>
    rw [collectReplacementSites, ite_eq_right active, ite_eq_right (Nat.not_le.mpr past), List.append_nil]
  | skipped active fits absent _ ih =>
    have misses : byteMatchesAt source old _ ≠ true := fun h => absent ((byteMatchesAt_iff fits).mp h)
    rw [collectReplacementSites, ite_eq_right active, ite_eq_left fits, ite_eq_right misses, ih]
  | selected active occurs _ ih =>
    rw [collectReplacementSites, ite_eq_right active, ite_eq_left occurs.1,
      ite_eq_left ((byteMatchesAt_iff occurs.1).mpr occurs), ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem nonempty_total (source old : ByteArray) (positive : 0 < old.size)
    (budget : Option Nat) (offset : Nat) : ∃ sites, NonemptyReplacementSites source old budget offset sites := by
  by_cases active : budget = some 0
  · subst budget
    exact ⟨[], .exhausted⟩
  by_cases fits : offset + old.size ≤ source.size
  · cases checked : byteMatchesAt source old offset with
    | true =>
      obtain ⟨sites, following⟩ := nonempty_total source old positive (budget.map (· - 1)) (offset + old.size)
      exact ⟨_, .selected active ((byteMatchesAt_iff fits).mp checked) following⟩
    | false =>
      obtain ⟨sites, following⟩ := nonempty_total source old positive budget (offset + 1)
      exact ⟨_, .skipped active fits (fun occurs => Bool.noConfusion
        (checked.symm.trans ((byteMatchesAt_iff fits).mpr occurs))) following⟩
  · exact ⟨[], .pastEnd active (Nat.lt_of_not_ge fits)⟩
termination_by source.size + 1 - offset
decreasing_by all_goals omega

private theorem insertion_eq {chars : List Char} {budget : Option Nat} {offset : Nat} {sites : List Nat}
    (ran : InsertionSites chars budget offset sites) (seen : List Nat) :
    collectInsertionSites chars budget offset seen = seen.reverse ++ sites := by
  induction ran generalizing seen with
  | @exhausted chars offset => cases chars <;> simp [collectInsertionSites]
  | last active => simp [collectInsertionSites, active]
  | before active _ ih =>
    simp only [collectInsertionSites, ite_eq_right active, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem insertion_total (chars : List Char) (budget : Option Nat) (offset : Nat) :
    ∃ sites, InsertionSites chars budget offset sites := by
  by_cases stopped : budget = some 0
  · subst budget
    exact ⟨[], .exhausted⟩
  cases chars with
  | nil => exact ⟨_, .last stopped⟩
  | cons c rest =>
    obtain ⟨sites, following⟩ := insertion_total rest (budget.map (· - 1)) (offset + c.utf8Size)
    exact ⟨_, .before stopped following⟩

theorem sites_eq {source old : String} {count : Int} {sites : List Nat}
    (ran : ReplacementSites source old count sites) : replacementSites source old count = sites := by
  cases ran with
  | nonempty nonempty selected =>
    simp only [replacementSites, dite_eq_right nonempty, nonempty_eq _ selected, List.reverse_nil, List.nil_append]
  | emptyNeedle empty selected =>
    simp only [replacementSites, dite_eq_left empty, insertion_eq selected, List.reverse_nil, List.nil_append]

theorem sites_total (source old : String) (count : Int) : ∃ sites, ReplacementSites source old count sites := by
  by_cases empty : old = ""
  · obtain ⟨sites, ran⟩ := insertion_total source.toList (replacementBudget count) 0
    exact ⟨sites, .emptyNeedle empty ran⟩
  · obtain ⟨sites, ran⟩ := nonempty_total source.toUTF8 old.toUTF8 (nonemptyUTF8Size empty)
      (replacementBudget count) 0
    exact ⟨sites, .nonempty empty ran⟩

/-- Selected occurrences are ordered and their endpoints are scalar boundaries. -/
inductive ValidReplacementSites (source : String) (width : Nat) : Nat → List Nat → Prop where
  | done {cursor : Nat} : ValidReplacementSites source width cursor []
  | next {cursor offset : Nat} {sites : List Nat} :
      cursor ≤ offset → (String.Pos.Raw.mk offset).IsValid source →
      (String.Pos.Raw.mk (offset + width)).IsValid source →
      ValidReplacementSites source width (offset + width) sites →
      ValidReplacementSites source width cursor (offset :: sites)

theorem sites_weaken {source : String} {width earlier cursor : Nat} {sites : List Nat}
    (prior : earlier ≤ cursor) (valid : ValidReplacementSites source width cursor sites) :
    ValidReplacementSites source width earlier sites := by
  cases valid with
  | done => exact .done
  | next ordered first last rest => exact .next (Nat.le_trans prior ordered) first last rest

private theorem nonempty_valid {source old : String} (nonempty : old ≠ "")
    {budget : Option Nat} {offset : Nat} {sites : List Nat}
    (selected : NonemptyReplacementSites source.toUTF8 old.toUTF8 budget offset sites) :
    ValidReplacementSites source old.toUTF8.size offset sites := by
  induction selected with
  | exhausted | pastEnd => exact .done
  | skipped _ _ _ _ ih => exact sites_weaken (Nat.le_succ _) ih
  | selected _ occurs _ ih =>
    obtain ⟨first, last⟩ := partitionMatch_boundaries nonempty occurs
    exact .next (Nat.le_refl _) first last ih

private theorem insertion_valid {source : String} {chars : List Char} {budget : Option Nat}
    {offset : Nat} {sites : List Nat} (selected : InsertionSites chars budget offset sites)
    (left : String) (split : source = left ++ String.ofList chars) (atOffset : offset = left.utf8ByteSize) :
    ValidReplacementSites source 0 offset sites := by
  induction selected generalizing left with
  | exhausted => exact .done
  | last active =>
    have valid : (String.Pos.Raw.mk _).IsValid source := String.Pos.Raw.isValid_iff_exists_append.mpr
      ⟨left, String.ofList [], split, String.Pos.Raw.ext (by simpa using atOffset)⟩
    exact .next (Nat.le_refl _) valid (by simpa using valid) .done
  | @before c chars budget offset sites active following ih =>
    have valid : (String.Pos.Raw.mk offset).IsValid source := String.Pos.Raw.isValid_iff_exists_append.mpr
      ⟨left, String.ofList (c :: chars), split, String.Pos.Raw.ext (by simpa using atOffset)⟩
    have nextSplit : source = (left ++ String.singleton c) ++ String.ofList chars := by
      rw [split, String.append_assoc, String.singleton_eq_ofList, ← String.ofList_append]
      rfl
    have nextAt : offset + c.utf8Size = (left ++ String.singleton c).utf8ByteSize := by
      rw [atOffset, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    exact .next (Nat.le_refl _) valid (by simpa using valid) (sites_weaken (by omega) (ih _ nextSplit nextAt))

theorem sites_valid {source old : String} {count : Int} {sites : List Nat}
    (ran : ReplacementSites source old count sites) : ValidReplacementSites source old.toUTF8.size 0 sites := by
  cases ran with
  | nonempty nonempty reached => exact nonempty_valid nonempty reached
  | emptyNeedle empty reached =>
    subst old
    exact insertion_valid reached "" (by simp [String.ofList_toList]) rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
