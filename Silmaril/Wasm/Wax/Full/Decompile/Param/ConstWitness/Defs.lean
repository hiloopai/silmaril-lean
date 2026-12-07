module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The typing environment used by the constant template's lowering witness. -/
def constTyping (b : BitVec 32) (store : Elab.Store) : Typing :=
  ⟨store, { remap := (constFieldCtx b).info.remap,
            structFields := (constFieldCtx b).info.structFields }⟩

/-- `Convert.intLit .i32` with independent source locations and empty hints. -/
def intLitAt (b : BitVec 32) (lo lop li : Loc) : Instr Loc :=
  if b.toInt < 0 then
    .mk (.unOp ⟨.neg, lop⟩ (.mk (.int (toString (-b.toInt).toNat)) li {})) lo {}
  else .mk (.int (toString b.toInt.toNat)) lo {}

/-- The production elaboration result required by the constant lowering driver. -/
def ConstElabWitnessAt (b : BitVec 32) (lf lo lop li : Loc) : Prop :=
  ∃ (op : Located UnOp) (a ai : Annot) (h hi : Hints) (store : Elab.Store),
    Elab.run constEnv
        (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [intLitAt b lo lop li] lf none) =
      .ok ([typedIntLit b op a ai h hi], store) ∧
    op.desc = .neg ∧ Lower.Hints.isEmpty h = true ∧
    (constTyping b store).valType? (typedIntLeaf b a ai h hi) = some .i32

def Task.constElabWitnessAt (b : BitVec 32) (lf lo lop li : Loc) : Prop :=
  ConstElabWitnessAt b lf lo lop li

end Silmaril.Wasm.Wax.Full.Decompile.Param
