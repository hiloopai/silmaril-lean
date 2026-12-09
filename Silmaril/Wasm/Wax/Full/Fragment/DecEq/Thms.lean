module

public import Silmaril.Wasm.Wax.Full.Fragment.DecEq.Defs
import Silmaril.Proofs.Wasm.Wax.Full.FragmentDecEq

@[expose] public section

/-! # Decidable equality on the Wax Core Fragment AST -/

namespace Silmaril.Wasm.Wax.Full.Fragment.DecEq

open Silmaril.Wasm.Wax

/-- `beq` decides equality of fragment instructions. -/
theorem beq_iff (a b : Instr) : beq a b = true ↔ a = b :=
  Proofs.beq_iff a b

instance : DecidableEq Instr := fun a b => decidable_of_iff _ (beq_iff a b)

end Silmaril.Wasm.Wax.Full.Fragment.DecEq

namespace Silmaril.Wasm.Wax

deriving instance DecidableEq for Attribute
deriving instance DecidableEq for ImportKind
deriving instance DecidableEq for ImportDecl
deriving instance DecidableEq for Field

end Silmaril.Wasm.Wax
