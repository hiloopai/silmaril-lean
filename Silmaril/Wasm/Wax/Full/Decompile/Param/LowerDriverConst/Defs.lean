module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs

@[expose] public section

/-! # The elaboration witness of the constant template (outstanding)

`Task.constElabWitness b` is the one fact about elaboration that the lowering driver of
`constAst b` still needs: the production elaboration of the template's body
`[Convert.intLit .i32 b]` returns the single typed literal `typedIntLit b …` and a store under
which the literal's `.int` node has value type `i32`; the `-` (when there is one) is `.neg`
and the outer node has no hints.

It is a `Prop`, not a theorem: it is the elaboration lane's to prove. Every lowering step
after it is proved (`lowerModule_constAst_of`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The typing the driver hands to `lowerFuncWith` for the store `store`. -/
def constTyping (b : BitVec 32) (store : Elab.Store) : Typing :=
  ⟨store, { remap := (constFieldCtx b).info.remap,
            structFields := (constFieldCtx b).info.structFields }⟩

/-- **Outstanding.** Elaboration of the constant template's body yields the typed literal. -/
def Task.constElabWitness (b : BitVec 32) : Prop :=
  ∃ (op : Located UnOp) (a ai : Annot) (h hi : Hints) (store : Elab.Store),
    Elab.run constEnv
        (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [Decompile.Convert.intLit .i32 b]
          Loc.dummy none) = .ok ([typedIntLit b op a ai h hi], store) ∧
    op.desc = .neg ∧ Lower.Hints.isEmpty h = true ∧
    (constTyping b store).valType? (typedIntLeaf b a ai h hi) = some .i32

end Silmaril.Wasm.Wax.Full.Decompile.Param
