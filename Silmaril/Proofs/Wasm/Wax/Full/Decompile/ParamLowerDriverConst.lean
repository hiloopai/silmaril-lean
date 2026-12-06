module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConstOut.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs

@[expose] public section

/-! # Proofs: the lowering driver on the constant template, from the elaboration witness -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constOut_eq (b : BitVec 32) (s : String) :
    ({ name := none,
       fields := [constTypesField (constFieldCtx b).info.remap, constFuncField s] ++ [] } :
      Target.Text.Module) = constLowered s := by
  with_unfolding_all rfl

theorem lowerModuleAll_constAst_of (b : BitVec 32) (hW : Task.constElabWitness b) :
    Lower.lowerModuleAll (constAst b) {} =
      .ok (constLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  obtain ⟨op, a, ai, h, hi, store, hE, hop, hh, hT⟩ := hW
  rw [lowerModuleAll_constAst_out, hE]
  have hF := lowerFuncWith_typedIntLit b store op a ai h hi hop hh hT
  simp only [Lower.liftDiag, Except.mapError, bind, Except.bind]
  erw [hF]
  simp only [recSentinel_const, synthesizedFields_const, List.map_nil, List.append_nil]
  rw [← constOut_eq b]
  rfl

theorem lowerModule_constAst_of (b : BitVec 32) (hW : Task.constElabWitness b) :
    Lower.lowerModule (constAst b) = .ok (constLowered (Decompile.Literal.intSpelling b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_constAst_of b hW]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
