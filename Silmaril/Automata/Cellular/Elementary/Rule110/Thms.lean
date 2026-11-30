module

public import Silmaril.Automata.Cellular.Elementary.Rule110.Defs
public import Silmaril.Automata.Cellular.Elementary.Thms
import Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.InitialRow
import Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.Ether

public section

namespace Silmaril.Automata.Cellular.Elementary.Rule110

/-- A repeated word has its length as a spatial period at every integer site. -/
theorem PeriodicWord.repeatFrom_add_length (word : PeriodicWord) (origin site : Int) :
    word.repeatFrom origin (site + (word.cells.length : Int)) = word.repeatFrom origin site :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.repeatFrom_add_length word origin site

theorem InitialRow.toConfig_left (row : InitialRow) (site : Int) (h : site < row.coreStart) :
    row.toConfig site = row.leftTail.repeatFrom row.coreStart site := by
  simp [toConfig, h]

theorem InitialRow.toConfig_core (row : InitialRow) (i : Nat) (hi : i < row.core.length) :
    row.toConfig (row.coreStart + (i : Int)) = row.core[i] :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.toConfig_core row i hi

theorem InitialRow.toConfig_right (row : InitialRow) (site : Int) (h : row.rightStart ≤ site) :
    row.toConfig site = row.rightTail.repeatFrom row.rightStart site :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.toConfig_right row site h

theorem InitialRow.toConfig_left_periodic (row : InitialRow) (site : Int)
    (h : site < row.coreStart) :
    row.toConfig (site - (row.leftTail.cells.length : Int)) = row.toConfig site := by
  rw [row.toConfig_left _ (by omega), row.toConfig_left site h]
  simpa using (row.leftTail.repeatFrom_add_length row.coreStart
    (site - (row.leftTail.cells.length : Int))).symm

theorem InitialRow.toConfig_right_periodic (row : InitialRow) (site : Int)
    (h : row.rightStart ≤ site) :
    row.toConfig (site + (row.rightTail.cells.length : Int)) = row.toConfig site := by
  rw [row.toConfig_right _ (by omega), row.toConfig_right site h]
  exact row.rightTail.repeatFrom_add_length row.rightStart site

/-- If the initial light cone lies in the left tail, that repeated word alone
determines the observation. -/
theorem InitialRow.observe_eq_leftTail (rule : LocalRule) (row : InitialRow) (time : Nat)
    (left : Int) (width : Nat) (h : left + (width : Int) + (time : Int) ≤ row.coreStart) :
    observe rule time row.toConfig left width =
      observe rule time (row.leftTail.repeatFrom row.coreStart) left width :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.observe_eq_leftTail rule row time left width h

/-- If the initial light cone lies in the right tail, that repeated word alone
determines the observation. -/
theorem InitialRow.observe_eq_rightTail (rule : LocalRule) (row : InitialRow) (time : Nat)
    (left : Int) (width : Nat) (h : row.rightStart ≤ left - (time : Int)) :
    observe rule time row.toConfig left width =
      observe rule time (row.rightTail.repeatFrom row.rightStart) left width :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.observe_eq_rightTail rule row time left width h

/-- One exact Rule 110 step reads the pure ether four sites to the right. -/
theorem step_ether (site : Int) : step (localRule rule110) ether site = ether (site + 4) :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.step_ether site

/-- At every natural time and integer site, the pure ether evolves by translation. -/
theorem evolve_ether (time : Nat) (site : Int) :
    evolve (localRule rule110) time ether site = ether (site + 4 * (time : Int)) :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.evolve_ether time site

/-- Seven is a temporal period for the entire evolving pure-ether row. -/
theorem evolve_ether_add_seven (time : Nat) :
    evolve (localRule rule110) (time + 7) ether = evolve (localRule rule110) time ether :=
  Silmaril.Proofs.Automata.Cellular.Elementary.Rule110.evolve_ether_add_seven time

end Silmaril.Automata.Cellular.Elementary.Rule110
