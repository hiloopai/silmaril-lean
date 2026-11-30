module
public import Silmaril.Formats.Lemon.Table.Construction.Actions.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Thms

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical

open Silmaril.Formats.Lemon.Table.Construction.Actions (ActionWitness)
open Silmaril.Formats.Lemon.Table.Runtime.Normalization (LogicalCell)

@[expose] public def sourceRow (w : ActionWitness) (index : Nat) : Option (List LogicalCell) :=
  if index < w.rowCount then some (((w.rowAt index).map (·.cells)).getD []) else none

public theorem sourceRow_eq (w : ActionWitness) (index : Nat) :
    w.rows[index]? = sourceRow w index := by
  simp only [ActionWitness.rows, Array.getElem?_ofFn, sourceRow]
  split <;> rfl

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical
