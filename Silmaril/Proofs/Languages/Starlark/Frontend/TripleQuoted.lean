module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Triple.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.TripleQuoted
open Silmaril.Languages.Starlark.Frontend
open Quoted

private theorem starts_iff (s : Cursor) (quote : Char) :
    s.startsTriple quote = true ↔ TripleClose quote s := by
  rcases s with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩, p⟩ <;>
    simp [Cursor.startsTriple, TripleClose, and_assoc]

private theorem pop_lt {s : Cursor} (nonempty : s.rest ≠ []) : s.pop.rest.length < s.rest.length := by
  rcases s with ⟨_ | ⟨c, tail⟩, p⟩
  · exact (nonempty rfl).elim
  · unfold Cursor.pop
    split <;> simp_all <;> omega

private def restore (reversed : List Char) (result : List Char × Cursor) : List Char × Cursor :=
  (reversed.reverse ++ result.1, result.2)

private theorem agrees {start quote s out} (scans : TripleScans start quote s out) :
    ∀ fuel reversed, s.rest.length < fuel →
      tripleQuoteBody start quote fuel s reversed = out.map (restore reversed) := by
  induction scans with
  | close close =>
    intro fuel reversed enough
    cases fuel with
    | zero => omega
    | succ fuel => simp [tripleQuoteBody, (starts_iff ..).mpr close, Except.map, restore]
  | eof empty =>
    intro fuel reversed enough
    cases fuel with
    | zero => omega
    | succ fuel => simp [tripleQuoteBody, Cursor.startsTriple, empty, Except.map]
  | dangling slash notClose empty =>
    intro fuel reversed enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have notStart := Bool.eq_false_iff.mpr (mt (starts_iff ..).mp notClose)
      simp [tripleQuoteBody, notStart, slash, empty, Except.map]
  | @char s c tail out head notClose notSlash _ ih =>
    intro fuel reversed enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have notStart := Bool.eq_false_iff.mpr (mt (starts_iff ..).mp notClose)
      have drop := pop_lt (s := s) (by simp [head])
      simp only [tripleQuoteBody, notStart, Bool.false_eq_true, ite_false, head, beq_iff_eq,
        ite_eq_right notSlash]
      rw [ih _ _ (by omega)]
      cases out <;> simp [Except.map, restore, List.append_assoc]
  | @escaped s tail c rest out slash notClose next _ ih =>
    intro fuel reversed enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have notStart := Bool.eq_false_iff.mpr (mt (starts_iff ..).mp notClose)
      have drop := pop_lt (s := s) (by simp [slash])
      have dropNext := pop_lt (s := s.pop) (by simp [next])
      simp only [tripleQuoteBody, notStart, Bool.false_eq_true, ite_false, slash, beq_self_eq_true,
        ite_true, next]
      rw [ih _ _ (by omega)]
      cases out <;> simp [Except.map, restore, List.append_assoc]

private theorem exists_scan (start : Position) (quote : Char) (fuel : Nat) (s : Cursor)
    (enough : s.rest.length < fuel) : ∃ out, TripleScans start quote s out := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    by_cases close : TripleClose quote s
    · exact ⟨_, .close close⟩
    cases head : s.rest with
    | nil => exact ⟨_, .eof head⟩
    | cons c tail =>
      have drop := pop_lt (s := s) (by simp [head])
      by_cases slash : c = '\\'
      · subst c
        cases next : s.pop.rest with
        | nil => exact ⟨_, .dangling head close next⟩
        | cons d rest =>
          have dropNext := pop_lt (s := s.pop) (by simp [next])
          obtain ⟨_, step⟩ := ih s.pop.pop (by omega)
          exact ⟨_, .escaped head close next step⟩
      · obtain ⟨_, step⟩ := ih s.pop (by omega)
        exact ⟨_, .char head close slash step⟩

theorem scan_iff (start : Position) (quote : Char) (fuel : Nat) (s : Cursor)
    (enough : s.rest.length < fuel) (out : Except Diagnostic (List Char × Cursor)) :
    TripleScans start quote s out ↔ tripleQuoteBody start quote fuel s [] = out := by
  have sound : ∀ result, TripleScans start quote s result → tripleQuoteBody start quote fuel s [] = result := by
    intro result step
    rw [agrees step fuel [] enough]
    cases result <;> simp [Except.map, restore]
  refine ⟨sound out, fun ran => ?_⟩
  obtain ⟨result, step⟩ := exists_scan start quote fuel s enough
  rw [← ran, sound result step]
  exact step

end Silmaril.Proofs.Languages.Starlark.Frontend.TripleQuoted
