module

public import Silmaril.Automata.Cellular.Elementary.Rule110.Defs

public section

namespace Silmaril.Proofs.Automata.Cellular.Elementary.Rule110

open Silmaril.Automata.Cellular.Elementary
open Silmaril.Automata.Cellular.Elementary.Rule110

theorem repeatFrom_add_length (word : PeriodicWord) (origin site : Int) :
    word.repeatFrom origin (site + (word.cells.length : Int)) = word.repeatFrom origin site := by
  have h : site + (word.cells.length : Int) - origin = site - origin + word.cells.length := by
    omega
  simp [PeriodicWord.repeatFrom, h, Int.add_emod_right]

theorem toConfig_core (row : InitialRow) (i : Nat) (hi : i < row.core.length) :
    row.toConfig (row.coreStart + (i : Int)) = row.core[i] := by
  have lower : ¬row.coreStart + (i : Int) < row.coreStart := by omega
  have upper : row.coreStart + (i : Int) < row.rightStart := by
    simp only [InitialRow.rightStart]
    omega
  simp only [InitialRow.toConfig, dite_eq_right lower, dite_eq_left upper]
  congr 1
  omega

theorem toConfig_right (row : InitialRow) (site : Int) (h : row.rightStart ≤ site) :
    row.toConfig site = row.rightTail.repeatFrom row.rightStart site := by
  have lower : ¬site < row.coreStart := by
    simp only [InitialRow.rightStart] at h
    omega
  simp [InitialRow.toConfig, lower, Int.not_lt.mpr h]

/-- Agreement on the half-open interval sampled by `window`. -/
private theorem window_eq_of_agree (a b : Config) (left : Int) (width : Nat)
    (agree : ∀ site, left ≤ site → site < left + (width : Int) → a site = b site) :
    window a left width = window b left width := by
  induction width generalizing left with
  | zero => rfl
  | succ width ih =>
    rw [window, window, agree left (by omega) (by omega), ih]
    intro site hlo hhi
    exact agree site (by omega) (by omega)

theorem observe_eq_leftTail (rule : LocalRule) (row : InitialRow) (time : Nat)
    (left : Int) (width : Nat) (h : left + (width : Int) + (time : Int) ≤ row.coreStart) :
    observe rule time row.toConfig left width =
      observe rule time (row.leftTail.repeatFrom row.coreStart) left width := by
  unfold observe
  rw [window_eq_of_agree row.toConfig (row.leftTail.repeatFrom row.coreStart)]
  intro site _ hhi
  have hs : site < row.coreStart := by omega
  simp [InitialRow.toConfig, hs]

theorem observe_eq_rightTail (rule : LocalRule) (row : InitialRow) (time : Nat)
    (left : Int) (width : Nat) (h : row.rightStart ≤ left - (time : Int)) :
    observe rule time row.toConfig left width =
      observe rule time (row.rightTail.repeatFrom row.rightStart) left width := by
  unfold observe
  rw [window_eq_of_agree row.toConfig (row.rightTail.repeatFrom row.rightStart)]
  intro site hlo _
  exact toConfig_right row site (by omega)

end Silmaril.Proofs.Automata.Cellular.Elementary.Rule110
