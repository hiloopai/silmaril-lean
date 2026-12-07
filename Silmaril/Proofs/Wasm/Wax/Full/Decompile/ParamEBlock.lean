module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # Proofs: decompile and AST of the block subprofile -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem pw_toE (t : IntType) : ∀ e : BTree, (e.toE t).pw = ([], e.wax t)
  | .local k => rfl
  | .bin o a b => by
    simp only [BTree.toE, ETree.pw, pw_toE t a, pw_toE t b, binPre, binArg, BTree.wax]; simp
  | .blk e => by
    simp only [BTree.toE, ETree.pw, pw_toE t e, BTree.wax]; rfl

theorem ty_toE (t : IntType) (sigs : List NumSig) : ∀ e : BTree,
    (e.toE t).ty? [.int t, .int t] sigs = some (.int t)
  | .local k => by
    rcases k with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · omega
  | .bin o a b => by simp [BTree.toE, ETree.ty?, ty_toE t sigs a, ty_toE t sigs b]
  | .blk e => by simp [BTree.toE, ETree.ty?, ty_toE t sigs e]

theorem decompile_b (t : IntType) (e : BTree) : Convert.decompile (bMod t e) = .ok (bAst t e) :=
  decompile_etreesMod _ (by simp) (by simp) (by intro p hp; simp at hp; subst hp; simp)
    (by simp [typesOk, typesOkL, embedL, EFn.toL, ETree.bodyTy?, ty_toE])

theorem ast_b (t : IntType) (e : BTree) : bAst t e = boundModuleAst t [e.wax t] := by
  simp only [bAst, etreesAst, etreesAstL, embedL, EFn.toL, List.map_cons, List.map_nil,
    List.zipIdx_cons, List.zipIdx_nil, List.cons_append, List.nil_append]
  simp [sigTypeField, etreeFnFieldL, sigFuncType, declsOf, ETree.stmts, pw_toE, boundModuleAst]

/-! ## Render -/

theorem isBlockLike_wax (t : IntType) : ∀ e : BTree, Render.isBlockLike (e.wax t) = e.isBlk
  | .local _ => by simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike, BTree.isBlk]
  | .blk _ => by simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike, BTree.isBlk]
  | .bin o a b => by
    cases o <;> simp [BTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.isBlockLike, BTree.isBlk, Convert.method]

theorem startsWithBlock_wax (t : IntType) : ∀ e : BTree, Render.startsWithBlock (e.wax t) = e.swb
  | .local _ => by
    simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock, BTree.swb]
  | .blk _ => by
    simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock, BTree.swb]
  | .bin o a b => by
    have ha := startsWithBlock_wax t a
    have hb := isBlockLike_wax t a
    cases o <;> simp_all [BTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.startsWithBlock, BTree.swb, Convert.method, Render.isBlockLike]

theorem isIntLit_wax (t : IntType) : ∀ e : BTree, Render.isIntLit (e.wax t) = false
  | .local _ => by simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isIntLit]
  | .blk _ => by simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isIntLit]
  | .bin o a b => by
    cases o <;> simp [BTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.isIntLit, Convert.method]

theorem indent_eq (n : Nat) : Render.indent n = String.ofList (bIndent n) := rfl

set_option linter.unusedSimpArgs false in
theorem render_b (t : IntType) : ∀ (e : BTree) (n p : Nat),
    Render.expr n p (e.wax t) = .ok (String.ofList (e.text t n p))
  | .local k, n, p => by
    simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident, Located.noLoc,
      Convert.L, Render.expr, Render.desc, BTree.text]
    rfl
  | .bin o a b, n, p => by
    have ha := render_b t a n
    have hb := render_b t b n
    have hia := isIntLit_wax t a
    cases o <;> (try (rename_i s; cases s)) <;>
    simp [BTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L, Convert.method,
      Render.expr, Render.desc, ha, hb, Render.binOp, Render.exprs, bind,
      Except.bind, pure, Except.pure, Convert.signage, Render.signage, Render.pAdd,
      Render.pMul, Render.pCmp, Render.pShift, Render.pAnd, Render.pOr, Render.pXor,
      Render.pPostfix, Render.pAssign, BTree.text, binLvl, isRot, LexInt.binSpell, rotName,
      Render.paren, toString, hia] <;>
    (rw [← String.toList_inj]; split <;> simp)
  | .blk e, n, p => by
    have he := render_b t e (n + 1) 1
    have hs := startsWithBlock_wax t e
    cases t <;>
    simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc,
      Render.expr, Render.desc, Render.blockType, Convert.numType, Render.valType, he, hs,
      Render.stmts, Render.braced, bind, Except.bind, pure, Except.pure, BTree.text, tyName,
      Render.pStmt, indent_eq, bIndent, Render.desc.label] <;>
    (rw [← String.toList_inj]; split <;> simp_all [bIndent, toString])

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP
