module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerTotal.Function
import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBodyTotal.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerAt.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerTotal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

private theorem preorder_append (a b : List Target.TInstr) :
    Target.preorderList (a ++ b) = Target.preorderList a ++ Target.preorderList b := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [Target.preorderList, ih, List.append_assoc]

/-- The emitted body needs neither a type remap for an instruction nor a `ref.func` declaration. -/
private theorem postPass (e : STree) :
    (∀ i ∈ Target.preorderList (stTcode e), Lower.typeRefs i = []) ∧
    Lower.refFuncs (Target.preorderList (stTcode e)) = [] := by
  induction e <;>
    simp_all [stTcode, preorder_append, Target.preorderList, Target.Instr.preorder, Lower.typeRefs,
      Lower.refFuncs, or_imp]

theorem lowerModule (e : STree) (p : Module Loc) (hp : SameUpToLoc p (boundModuleAst .i32 [e.wax])) :
    Lower.lowerModule p = .ok (oneFuncLowered .i32 (stTcode e)) := by
  obtain ⟨ls, i, rfl, hi⟩ := e.located_of_sameUpToLoc p hp
  have hsh := STree.shaped_of_reloc ⟨0, 0⟩ e i hi
  obtain ⟨st, hrun, hsz, hinv⟩ :=
    elabFunction (Lower.funcRefsOf (boundModuleAstAt .i32 ls [i]) false)
      { boundEnvAt .i32 ls with globals := [] } ls hsh
  have hty := STree.lowTyped_typedAt
    ⟨st, { (boundFieldCtxAt .i32 ls [i]).info with sideRemap := fun _ _ => none }⟩ 3 hinv hsh
    (STree.noHints_of_reloc ⟨0, 0⟩ hsh hi) 3 (Nat.le_refl _) (by simp only [hsz]; omega)
  have hcode := mapM_lowerWith_sTree_entry_total (boundL .i32) _ hty
  have ha : (Fragment.lowerEntry none (treeSign .i32).params).allocated = [] := rfl
  obtain ⟨hrefs, hfun⟩ := postPass e
  rw [lowerModule_boundModuleAstAt_of .i32 ls [i] _ st [stTcode e]
    (Fragment.lowerEntry none (treeSign .i32).params) hrun
    (by rwa [lanes_boundFieldCtxAt]) (by simpa using hrefs) (by simp [ha]) (by simpa using hfun)]
  rw [remap_boundFieldCtxAt .i32 ls _ [e.wax], ha,
    show (boundFieldCtx .i32 [e.wax]).info.remap = id from funext (remap_bound .i32 [e.wax])]
  simp [boundTypesField, boundFuncOut, oneFuncLowered, typesField, funcTypeUse, Lower.recType,
    Lower.index, Lower.funcType, treeSign, boundTypeT0, Decompile.Convert.L, Located.noLoc,
    Decompile.Convert.ident, funcName_zero, typeName_zero, Lower.subType, Lower.valType,
    Decompile.Convert.numType, tval]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerTotal
