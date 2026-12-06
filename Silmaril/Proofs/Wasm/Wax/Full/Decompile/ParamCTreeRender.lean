module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Thms

@[expose] public section

/-! # Proofs: production render of constant receivers and constant-receiver rotations

These reuse the lexer lane's leaf render equation `LexInt.render_litWax`. In
`Render.desc`'s `.structGet` case, the receiver gets parentheses exactly when it is an integer
literal (`isIntLit_litWax_i32`, `isIntLit_litWax_i64`). Together they give the receiver text
(`render_structGet_lit`). A rotation is `Convert.method`, a call of a `structGet`, so its text
follows given the rendering of its argument (`render_rot_lit`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRender

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem isIntLit_litWax_i32 (b : BitVec Silmaril.Wasm.IntType.i32.width) : Render.isIntLit (litWax .i32 b) = !litNeg b := by
  show Render.isIntLit (signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs))) = _
  unfold signed litNeg
  by_cases h : b.toInt < 0 <;> simp [h] <;> rfl

theorem isIntLit_litWax_i64 (b : BitVec Silmaril.Wasm.IntType.i64.width) : Render.isIntLit (litWax .i64 b) = false := rfl

theorem render_recv (n : Nat) (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    (do let r ← Render.expr n Render.pPostfix (litWax t b)
        pure (Render.paren (Render.isIntLit (litWax t b)) r) : Render.R String) =
      .ok (String.ofList (recvText t b)) := by
  rw [render_litWax]
  cases t with
  | i32 =>
    rw [isIntLit_litWax_i32]
    simp only [recvText, leafText, leafParen, Render.pPostfix]
    by_cases h : litNeg b = true
    · simp [h, Render.paren]
    · have h' : litNeg b = false := by simpa using h
      simp only [h', Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Render.paren]
      show Except.ok _ = Except.ok _
      congr 1
      rw [← String.toList_inj]; simp
  | i64 =>
    rw [isIntLit_litWax_i64]
    simp only [recvText, Render.paren, Bool.false_eq_true, ↓reduceIte]
    rfl


/-- **Receiver text**: `.field` on a constant renders as the parenthesized literal, a dot, and
the field name. -/
theorem render_structGet_lit (n p : Nat) (t : Silmaril.Wasm.IntType) (b : BitVec t.width)
    (x : Ident) :
    Render.desc n p (.structGet (litWax t b) x) =
      .ok (Render.paren (decide (Render.pPostfix < p)) (String.ofList (recvText t b) ++ "." ++ x.desc)) := by
  have h := render_recv n t b
  simp only [Render.desc]
  revert h
  cases Render.expr n Render.pPostfix (litWax t b) with
  | error e => intro h; cases h
  | ok r =>
    intro h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h ⊢
    rw [h]
    simp [Render.pPostfix]; rfl


/-- **A rotation whose receiver is a constant**, given the rendering `s` of its argument. -/
theorem render_rot_lit (n p : Nat) (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp)
    (hr : isRot o = true) (b : BitVec t.width) (c : CTree t) (s : String)
    (hc : Render.expr n Render.pAssign c.wax = .ok s) :
    Render.expr n p (CTree.bin o (.lit b) c).wax =
      .ok (Render.paren (decide (Render.pPostfix < p))
        (String.ofList (recvText t b) ++ "." ++ rotName o ++ "(" ++ s ++ ")")) := by
  have hg := render_structGet_lit n Render.pPostfix t b (Convert.ident (rotName o))
  cases o <;> simp [isRot] at hr <;>
  · simp only [CTree.wax, binBody, Convert.intBinOp, Convert.method, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.expr]
    simp only [rotName,
      show (Silmaril.Wasm.IntBinOp.rotl == Silmaril.Wasm.IntBinOp.rotl) = true from rfl,
      show (Silmaril.Wasm.IntBinOp.rotr == Silmaril.Wasm.IntBinOp.rotl) = false from rfl,
      ↓reduceIte, Bool.false_eq_true] at hg
    simp only [Render.desc, rotName,
      show (Silmaril.Wasm.IntBinOp.rotl == Silmaril.Wasm.IntBinOp.rotl) = true from rfl,
      show (Silmaril.Wasm.IntBinOp.rotr == Silmaril.Wasm.IntBinOp.rotl) = false from rfl,
      ↓reduceIte, Bool.false_eq_true]
    rw [show ∀ d, Render.expr n Render.pPostfix (Instr.mk d Loc.dummy {}) = Render.desc n Render.pPostfix d
      from fun _ => rfl, hg]
    simp only [Render.exprs, hc, bind, Except.bind, pure, Except.pure, Render.pPostfix]
    simp [Render.paren, Convert.ident, Convert.L, Located.noLoc]
    by_cases h : 13 < p <;> simp [h] <;> rfl


/-- The receiver text is the leaf text, with the parentheses `structGet` adds exactly for a
non-negative `i32` literal. Negative `i32` and all `i64` literals are already parenthesized at
postfix level. -/
theorem recvText_eq (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    recvText t b = if Render.isIntLit (litWax t b) then '(' :: (leafText t Render.pPostfix b ++ [')'])
      else leafText t Render.pPostfix b := by
  cases t with
  | i32 =>
    rw [isIntLit_litWax_i32]
    by_cases h : litNeg b = true <;> simp [h, recvText, leafText, leafParen, Render.pPostfix]
  | i64 => rw [isIntLit_litWax_i64]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRender
