module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeSection.OperandOrder.Core.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeSection.OperandOrder.Core

public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeSection.OperandOrder.Core

open Wasm.Validation

/-- A pointwise typing with one well-formed Core result per instruction gives
    the sequence that exact result vector, in order, with no local initializations. -/
theorem ordered {C : Context} {is : List Wasm.Instr} {ts : List CValType}
    (h : List.Forall₂ (fun i t => InstrOk C i (.plain [] [t]) ∧ TyOk C.toTypeCtx t) is ts) :
    InstrsOk C is (.plain [] ts) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.BecomeSection.OperandOrder.Core.ordered h

/-- Above any well-formed input stack, set-local reads and raw scalar constants
    contribute one result per occurrence, last on top. The instructions are unchanged. -/
theorem leaves {C : Context} {is : List Wasm.Instr} {ts S : List CValType}
    (h : List.Forall₂ (Leaf C) is ts) (ok : ResultOk C.toTypeCtx S) :
    InstrsOk C is (.plain S (S ++ ts)) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.BecomeSection.OperandOrder.Core.leaves h ok

end Silmaril.Wasm.Wax.Full.Lower.BecomeSection.OperandOrder.Core
