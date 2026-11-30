module

public import Silmaril.Computability.BusyBeaver.NamedTable.Defs

public section

namespace Silmaril.Computability.BusyBeaver.NamedTable.Proofs

theorem step_eq_filter_physical {states symbols : Nat} [Inhabited (Fin symbols)]
    (table : NamedTable states symbols) (c : Config (Fin states) (Fin symbols)) :
    (table.toMachine.step c).map workingConfig =
      (table.toPhysicalMachine.step (workingConfig c)).filter (fun next => next.state.isSome) := by
  simp only [Machine.step, toMachine, toPhysicalMachine, workingConfig, Option.map_some]
  generalize ((table.rows.get c.state).2).get c.tape.head = cell
  obtain ⟨write, move, target⟩ := cell
  cases target <;> rfl

end Silmaril.Computability.BusyBeaver.NamedTable.Proofs
