module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB

open Cat CatSmt Silmaril.Logic.Smt WitnessSmt GenericExtraction.ModelUB

/-- The compiled pinned diagnostic binding, not an assertion of race freedom.
The pinned name resolves; `eval_cells` proves every cell evaluates as a Boolean. -/
def raceCells {n : Nat} (x : Fixed n) : FiniteGuarded.TermMatrix n :=
  (compileNamed RC11.program (catInputs x) (.ordinary "race")).toOption.getD (fun _ _ => .bool false)

/-- Evaluate the existing witness guard and the compiled race cells in the same
model. Use only with the checked-model theorem, which rules out failed reads. -/
def readout {n : Nat} (x : Fixed n) (ρ : Model) : Readout n :=
  let isTrue := fun t : Term => t.eval (declarations n) ρ == some (.bool true)
  ⟨fun a => isTrue ((catInputs x).active a), fun a b => isTrue (raceCells x a b)⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB
