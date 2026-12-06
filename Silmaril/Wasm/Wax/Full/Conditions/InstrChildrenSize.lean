module

public import Silmaril.Wasm.Wax.Full.Conditions.Children
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.InstrChildrenSize

@[expose] public section

/-! # Strict size descent for `instrChildren`

Every child that `instrChildren` lists is strictly smaller, under ordinary `sizeOf`,
than its parent instruction. This covers all constructors, so it is the
`decreasing_by` fact for a total, structurally sized form of the `partial`
`instrItems` visitor. The visitor itself is unchanged here. -/

namespace Silmaril.Wasm.Wax.Full.Conditions

open Silmaril.Wasm.Wax.Full

theorem instrChildren_sizeOf_lt_desc {d : InstrDesc Loc} {i : Instr Loc}
    (h : i ∈ instrChildren d) : sizeOf i < sizeOf d :=
  Proofs.Wasm.Wax.Full.Conditions.InstrChildrenSize.instrChildren_sizeOf_lt_desc h

theorem instrChildren_sizeOf_lt {d : InstrDesc Loc} {info : Loc} {hints : Hints}
    {i : Instr Loc} (h : i ∈ instrChildren d) :
    sizeOf i < sizeOf (Instr.mk d info hints) :=
  Proofs.Wasm.Wax.Full.Conditions.InstrChildrenSize.instrChildren_sizeOf_lt h

end Silmaril.Wasm.Wax.Full.Conditions
