module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Thms

@[expose] public section

/-! # Proofs: production render of every operator tree with constant leaves

`render_ctree` is an induction over the tree, at every precedence:

* a parameter is printed as its name;
* a constant leaf uses `LexInt.render_litWax`;
* a non-rotation node is unfolded through `Render.desc .binOp`, as in the lexer lane's
  `render_opTree`;
* a rotation with a constant receiver uses `render_rot_lit`;
* a rotation with any other receiver uses `Render.isIntLit _ = false`, so the receiver is printed
  without extra parentheses.

`text_toC` relates the model to `opText` on the constant-free trees. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

set_option linter.unusedSimpArgs false in
theorem render_ctree (n : Nat) {t : Silmaril.Wasm.IntType} : ∀ (c : CTree t) (p : Nat),
    Render.expr n p c.wax = .ok (String.ofList (c.text p))
  | .param k, p => by
    simp [CTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident,
      Located.noLoc, Convert.L, Render.expr, Render.desc, CTree.text]
    rfl
  | .lit b, p => by simp only [CTree.wax, CTree.text]; exact render_litWax n p t b
  | .bin o a b, p => by
    have ha := render_ctree n a
    have hb := render_ctree n b
    cases ho : isRot o
    · cases o <;> (try (rename_i s; cases s)) <;> simp [isRot] at ho <;>
      simp [CTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
        Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
        Convert.method, Render.expr, Render.desc, ha, hb, Render.binOp, Render.exprs, bind,
        Except.bind, pure, Except.pure, Convert.signage, Render.signage, Render.pAdd,
        Render.pMul, Render.pCmp, Render.pShift, Render.pAnd, Render.pOr, Render.pXor,
        Render.pPostfix, Render.pAssign, CTree.text, binLvl, isRot, binSpell, rotName, Render.paren,
        toString] <;>
      (rw [← String.toList_inj]; split <;> simp)
    · cases a with
      | lit c =>
        rw [render_rot_lit n p t o ho c b _ (hb Render.pAssign)]
        cases o <;> simp [isRot] at ho <;>
        simp [CTree.text, CTree.lit?, binLvl, isRot, rotName, Render.paren, Render.pPostfix] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])
      | param k =>
        have hia : Render.isIntLit (CTree.param k : CTree t).wax = false := rfl
        rw [show (CTree.bin o (CTree.param k : CTree t) b).wax = binBody o (CTree.param k : CTree t).wax b.wax from rfl]
        generalize (CTree.param k : CTree t).wax = WA at ha hia ⊢
        generalize b.wax = WB at hb ⊢
        cases o <;> simp [isRot] at ho <;>
        simp [binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
          Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
          Convert.method, Render.expr, Render.desc, ha, hb, hia, Render.exprs, bind,
          Except.bind, pure, Except.pure, Render.pPostfix, Render.pAssign, CTree.text, CTree.lit?,
          binLvl, isRot, rotName, Render.paren, toString] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])
      | bin o' a' b' =>
        have hia : Render.isIntLit (CTree.bin o' a' b').wax = false := by cases o' <;> rfl
        rw [show (CTree.bin o (CTree.bin o' a' b') b).wax = binBody o (CTree.bin o' a' b').wax b.wax from rfl]
        generalize (CTree.bin o' a' b').wax = WA at ha hia ⊢
        generalize b.wax = WB at hb ⊢
        cases o <;> simp [isRot] at ho <;>
        simp [binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
          Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
          Convert.method, Render.expr, Render.desc, ha, hb, hia, Render.exprs, bind,
          Except.bind, pure, Except.pure, Render.pPostfix, Render.pAssign, CTree.text, CTree.lit?,
          binLvl, isRot, rotName, Render.paren, toString] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])

theorem text_toC {t : Silmaril.Wasm.IntType} : ∀ (e : OpTree) (p : Nat),
    (e.toC : CTree t).text p = opText p e
  | .param _, _ => rfl
  | .bin o a b, p => by
    have ha := text_toC (t := t) a
    have hb := text_toC (t := t) b
    have hn : (a.toC : CTree t).lit? = none := by cases a <;> rfl
    simp only [OpTree.toC, CTree.text, opText, hn, ha, hb, Render.pPostfix, Render.pAssign]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeText
