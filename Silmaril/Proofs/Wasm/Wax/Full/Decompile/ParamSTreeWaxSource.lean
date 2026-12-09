module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The stack code of the `ETree` packaging is the shared Core code. -/
theorem toE_code : ∀ e : STree, e.toE.code = stCode e
  | .local k => rfl
  | .bin o a b => by simp [STree.toE, ETree.code, stCode, toE_code a, toE_code b]
  | .blk e => by simp [STree.toE, ETree.code, stCode, toE_code e]
  | .ite c a b => by
      simp [STree.toE, ETree.code, stCode, toE_code c, toE_code a, toE_code b]

/-- The production conversion of the `ETree` packaging has no statement prefix. -/
theorem toE_pw : ∀ e : STree, e.toE.pw = ([], e.wax)
  | .local k => rfl
  | .bin o a b => by
      simp [STree.toE, ETree.pw, STree.wax, binPre, binArg, toE_pw a, toE_pw b]
  | .blk e => by simp [STree.toE, ETree.pw, STree.wax, toE_pw e]
  | .ite c a b => by
      simp [STree.toE, ETree.pw, STree.wax, toE_pw c, toE_pw a, toE_pw b]

/-- Every packaged `STree` has the declared `i32` result type. -/
theorem toE_ty (sigs : List NumSig) : ∀ e : STree,
    e.toE.ty? [.int .i32, .int .i32] sigs = some (.int .i32)
  | .local k => by
      have hk : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk with h0 | h1
      · have hk0 : k = ⟨0, by decide⟩ := Fin.ext h0
        subst k
        rfl
      · have hk1 : k = ⟨1, by decide⟩ := Fin.ext h1
        subst k
        rfl
  | .bin o a b => by simp [STree.toE, ETree.ty?, toE_ty sigs a, toE_ty sigs b]
  | .blk e => by simp [STree.toE, ETree.ty?, toE_ty sigs e]
  | .ite c a b => by
      simp [STree.toE, ETree.ty?, toE_ty sigs c, toE_ty sigs a, toE_ty sigs b]

/-- The `etreesMod` packaging is definitionally the shared `treeMod` shell. -/
theorem stMod_eq (e : STree) :
    etreesMod [("run", stEFn e)] = treeMod .i32 (stCode e) := by
  simp [etreesMod, etreesModL, embedL, EFn.toL, stEFn, toE_code, treeMod, sigRec, sigSub,
    Decompile.Convert.idx, fidx]

/-- The packaged AST is the canonical one-function shell around `STree.wax`. -/
theorem stAst_eq_bound (e : STree) : stAst e = boundModuleAst .i32 [e.wax] := by
  simp [stAst, stEFn, etreesAst, etreesAstL, embedL, EFn.toL, sigTypeField, etreeFnFieldL,
    sigFuncType, declsOf, ETree.stmts, toE_pw, boundModuleAst]

/-- **Production decompilation of every nested `STree` body.** -/
theorem decompile_stTree (e : STree) :
    Convert.decompile (treeMod .i32 (stCode e)) = .ok (stAst e) := by
  rw [← stMod_eq e]
  apply decompile_etreesMod [("run", stEFn e)]
  · simp
  · simp
  · intro p hp
    simp at hp
    subst hp
    simp [stEFn]
  · simp only [typesOk, typesOkL, embedL, EFn.toL, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil]
    have hty := toE_ty [(stEFn e).1] e
    simpa [stEFn, efnSigsL, ETree.bodyTy?] using hty

/-- The decompiler result is exactly the canonical shell around the shared Wax expression. -/
theorem decompile_stTree_bound (e : STree) :
    Convert.decompile (treeMod .i32 (stCode e)) = .ok (boundModuleAst .i32 [e.wax]) := by
  rw [decompile_stTree, stAst_eq_bound]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource
