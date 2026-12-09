module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeRead.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Thms

@[expose] public section

/-! # Proofs: production render of every constant tree with direct calls

`render_ktree` follows `CTreeText.render_ctree`, by induction over the tree. The new case is a
direct call: `Render.expr`'s `.call` case prints the callee at `pPostfix` (its name) and the two
arguments at `pAssign`, joined by `", "`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRender

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem render_name (n p : Nat) (x : String) :
    Render.expr n p (Convert.mk (.get (Convert.ident x))) = .ok x := by
  simp [Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
    Render.expr, Render.desc]
  rfl

/-- `CTreeRender.render_rot_lit` with the argument given as any expression `w` (the merged lemma
takes a `CTree` argument). The proof is the same, from `render_structGet_lit`. -/
theorem render_rot_lit_any (n p : Nat) (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp)
    (hr : isRot o = true) (b : BitVec t.width) (w : Instr Loc) (s : String)
    (hc : Render.expr n Render.pAssign w = .ok s) :
    Render.expr n p (binBody o (litWax t b) w) =
      .ok (Render.paren (decide (Render.pPostfix < p))
        (String.ofList (recvText t b) ++ "." ++ rotName o ++ "(" ++ s ++ ")")) := by
  have hg := render_structGet_lit n Render.pPostfix t b (Convert.ident (rotName o))
  cases o <;> simp [isRot] at hr <;>
  · simp only [binBody, Convert.intBinOp, Convert.method, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.expr]
    simp only [rotName,
      show (Silmaril.Wasm.IntBinOp.rotl == Silmaril.Wasm.IntBinOp.rotl) = true from rfl,
      show (Silmaril.Wasm.IntBinOp.rotr == Silmaril.Wasm.IntBinOp.rotl) = false from rfl,
      ↓reduceIte, Bool.false_eq_true] at hg
    simp only [Render.desc, rotName,
      show (Silmaril.Wasm.IntBinOp.rotl == Silmaril.Wasm.IntBinOp.rotl) = true from rfl,
      show (Silmaril.Wasm.IntBinOp.rotr == Silmaril.Wasm.IntBinOp.rotl) = false from rfl,
      ↓reduceIte, Bool.false_eq_true]
    rw [show ∀ d, Render.expr n Render.pPostfix (Instr.mk d Loc.dummy {}) =
      Render.desc n Render.pPostfix d from fun _ => rfl, hg]
    simp only [Render.exprs, hc, bind, Except.bind, pure, Except.pure, Render.pPostfix]
    simp [Render.paren, Convert.ident, Convert.L, Located.noLoc]
    by_cases h : 13 < p <;> simp [h] <;> rfl

set_option linter.unusedSimpArgs false in
theorem render_ktree (n : Nat) {t : Silmaril.Wasm.IntType} : ∀ (c : KTree t) (p : Nat),
    Render.expr n p c.wax = .ok (String.ofList (c.text p))
  | .param k, p => by
    simp only [KTree.wax, KTree.text, String.ofList_toList]; exact render_name n p _
  | .lit b, p => by simp only [KTree.wax, KTree.text]; exact render_litWax n p t b
  | .call j a b, p => by
    have ha := render_ktree n a Render.pAssign
    have hb := render_ktree n b Render.pAssign
    simp only [KTree.wax]
    generalize a.wax = WA at ha ⊢
    generalize b.wax = WB at hb ⊢
    simp [Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr, Render.desc, render_name, ha, hb,
      Render.exprs, bind, Except.bind, pure, Except.pure, KTree.text, Render.paren]
    rw [← String.toList_inj]
    by_cases h : 13 < p <;>
      simp [h, Render.pPostfix, Convert.ident, Convert.L, Located.noLoc, toString]
  | .bin o a b, p => by
    have ha := render_ktree n a
    have hb := render_ktree n b
    cases ho : isRot o
    · cases o <;> (try (rename_i s; cases s)) <;> simp [isRot] at ho <;>
      simp [KTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
        Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
        Convert.method, Render.expr, Render.desc, ha, hb, Render.binOp, Render.exprs, bind,
        Except.bind, pure, Except.pure, Convert.signage, Render.signage, Render.pAdd,
        Render.pMul, Render.pCmp, Render.pShift, Render.pAnd, Render.pOr, Render.pXor,
        Render.pPostfix, Render.pAssign, KTree.text, binLvl, isRot, binSpell, rotName,
        Render.paren, toString] <;>
      (rw [← String.toList_inj]; split <;> simp)
    · cases a with
      | lit c =>
        rw [show (KTree.bin o (KTree.lit c : KTree t) b).wax = binBody o (litWax t c) b.wax
          from rfl, render_rot_lit_any n p t o ho c b.wax _ (hb Render.pAssign)]
        cases o <;> simp [isRot] at ho <;>
        simp [KTree.text, KTree.lit?, binLvl, isRot, rotName, Render.paren, Render.pPostfix] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])
      | param k =>
        have hia : Render.isIntLit (KTree.param k : KTree t).wax = false := rfl
        rw [show (KTree.bin o (KTree.param k : KTree t) b).wax =
          binBody o (KTree.param k : KTree t).wax b.wax from rfl]
        generalize (KTree.param k : KTree t).wax = WA at ha hia ⊢
        generalize b.wax = WB at hb ⊢
        cases o <;> simp [isRot] at ho <;>
        simp [binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
          Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
          Convert.method, Render.expr, Render.desc, ha, hb, hia, Render.exprs, bind,
          Except.bind, pure, Except.pure, Render.pPostfix, Render.pAssign, KTree.text,
          KTree.lit?, binLvl, isRot, rotName, Render.paren, toString] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])
      | bin o' a' b' =>
        have hia : Render.isIntLit (KTree.bin o' a' b').wax = false := by cases o' <;> rfl
        rw [show (KTree.bin o (KTree.bin o' a' b') b).wax =
          binBody o (KTree.bin o' a' b').wax b.wax from rfl]
        generalize (KTree.bin o' a' b').wax = WA at ha hia ⊢
        generalize b.wax = WB at hb ⊢
        cases o <;> simp [isRot] at ho <;>
        simp [binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
          Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
          Convert.method, Render.expr, Render.desc, ha, hb, hia, Render.exprs, bind,
          Except.bind, pure, Except.pure, Render.pPostfix, Render.pAssign, KTree.text,
          KTree.lit?, binLvl, isRot, rotName, Render.paren, toString] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])
      | call j' a' b' =>
        have hia : Render.isIntLit (KTree.call j' a' b' : KTree t).wax = false := rfl
        rw [show (KTree.bin o (KTree.call j' a' b') b).wax =
          binBody o (KTree.call j' a' b').wax b.wax from rfl]
        generalize (KTree.call j' a' b' : KTree t).wax = WA at ha hia ⊢
        generalize b.wax = WB at hb ⊢
        cases o <;> simp [isRot] at ho <;>
        simp [binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
          Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L,
          Convert.method, Render.expr, Render.desc, ha, hb, hia, Render.exprs, bind,
          Except.bind, pure, Except.pure, Render.pPostfix, Render.pAssign, KTree.text,
          KTree.lit?, binLvl, isRot, rotName, Render.paren, toString] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRender
