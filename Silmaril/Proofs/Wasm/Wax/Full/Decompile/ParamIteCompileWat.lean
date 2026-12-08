module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeCompileWat
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlock

@[expose] public section

/-! # Proofs: condition-freeness and input validity of the shared `if` model -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteCompileWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Conditions

theorem occInstr_iWax (c a b : BTree) : occInstr (iWax c a b) = [] := by
  simp [iWax, Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
    occBlock, occOptBlock, occInstrs, BTreeCompileWat.occInstr_btwax]

theorem occModule_iAst (c a b : BTree) : occModule (iAst c a b) = [] := by
  rw [ast_i]
  simp [boundModuleAst, Convert.L, Located.noLoc, occModule, occLocatedFields,
    occLocatedField, occField, occInstrs, occInstr_iWax, occAttrs, occAttr, Convert.stringAttr,
    occOptInstr, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]

theorem openConds_ite {c a b : BTree} {p : Module Loc} (hs : SameUpToLoc p (iAst c a b)) :
    Pipeline.openConds p = [] :=
  openConds_of_sameUpToLoc hs (occModule_iAst c a b)

theorem iMod_valid (c a b : BTree) : Silmaril.Wasm.Validation.ModuleValid (iMod c a b) :=
  etreesMod_valid _ (by simp [iFns]) (by simp [iFns])
    (by intro p hp; simp [iFns] at hp; subst hp; simp)
    (by simp [iFns, typesOk, typesOkL, embedL, EFn.toL, ETree.bodyTy?, ETree.ty?,
      EBlockP.ty_toE])

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteCompileWat
