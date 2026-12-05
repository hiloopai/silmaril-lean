module

public import Silmaril.Cerberus.Bmc.CoreStoreValue.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreStoreValue.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreStoreValue

open Core.Dynamics

/-- The checker extracts exactly the declarative normalized store operands. -/
theorem operand_iff {a : Type} (act : StoreSyntax a) (p : PE) :
    operand act = some p ↔ StoreOperand act p :=
  Proofs.Cerberus.Bmc.CoreStoreValue.operand_iff act p

/-- A returned integer is exactly the payload of a specified loaded integer
computed by Core for the admitted operand in the supplied environment. Any
positive evaluation depth gives the same result on these two shapes. -/
theorem evaluate_iff {a : Type} (file : Program) (env : Env) (act : StoreSyntax a)
    (n : Int) (depth : Nat) : evaluate file env act = some n ↔
    ∃ p, StoreOperand act p ∧ evalUpdate ∅ (depth + 1) file p env =
      .ok (.loaded (.specified (.integer n))) :=
  Proofs.Cerberus.Bmc.CoreStoreValue.evaluate_iff file env act n depth

end Silmaril.Cerberus.Bmc.CoreStoreValue
