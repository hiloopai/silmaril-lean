module

public import Silmaril.Computability.BusyBeaver.NamedTable.Defs
import Silmaril.Proofs.Computability.BusyBeaver.NamedTable

public section

namespace Silmaril.Computability.BusyBeaver.NamedTable

/-- Both execution views agree on working steps. The BB view filters out the terminal move. -/
theorem step_eq_filter_physical {states symbols : Nat} [Inhabited (Fin symbols)]
    (table : NamedTable states symbols) (c : Config (Fin states) (Fin symbols)) :
    (table.toMachine.step c).map workingConfig =
      (table.toPhysicalMachine.step (workingConfig c)).filter (fun next => next.state.isSome) :=
  Proofs.step_eq_filter_physical table c

/-- Each source working state has a physical move, including a move into the terminal state. -/
theorem step_physical_isSome {states symbols : Nat} [Inhabited (Fin symbols)]
    (table : NamedTable states symbols) (c : Config (Fin states) (Fin symbols)) :
    (table.toPhysicalMachine.step (workingConfig c)).isSome = true :=
  rfl

end Silmaril.Computability.BusyBeaver.NamedTable
