module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeRender

@[expose] public section

/-! # Production render of a constant receiver and of a constant-receiver rotation

For both integer widths and every bit pattern:

* `recvText_eq`: the receiver text is the leaf text `LexInt.leafText t Render.pPostfix b`, plus the parentheses
  `Render.desc` adds exactly for a non-negative `i32` literal. Negative `i32` and all `i64` literals
  are already parenthesized;
* `render_structGet_lit`: `.x` on a constant renders as `recvText t b ++ "." ++ x`, parenthesized
  above postfix level. This is the reusable receiver equation;
* `render_rot_lit`: a rotation `CTree.bin o (.lit b) c` renders as
  `recvText t b ++ "." ++ rotName o ++ "(" ++ s ++ ")"`. Here `s` is a hypothesis: any successful
  rendering of the argument `c` at argument level.

These are render equations only. They make no lexer or parser claim. The total expression render
theorem built on them is `CTreeText.render_ctree`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The receiver text is the leaf text, plus parentheses exactly for an integer-literal leaf. -/
theorem recvText_eq (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    recvText t b = if Render.isIntLit (litWax t b) then '(' :: (leafText t Render.pPostfix b ++ [')'])
      else leafText t Render.pPostfix b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRender.recvText_eq t b

/-- **Receiver text**: `.x` on a constant. -/
theorem render_structGet_lit (n p : Nat) (t : Silmaril.Wasm.IntType) (b : BitVec t.width)
    (x : Ident) :
    Render.desc n p (.structGet (litWax t b) x) =
      .ok (Render.paren (decide (Render.pPostfix < p))
        (String.ofList (recvText t b) ++ "." ++ x.desc)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRender.render_structGet_lit n p t b x

/-- **A rotation whose receiver is a constant**, given the rendering `s` of its argument. -/
theorem render_rot_lit (n p : Nat) (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp)
    (hr : isRot o = true) (b : BitVec t.width) (c : CTree t) (s : String)
    (hc : Render.expr n Render.pAssign c.wax = .ok s) :
    Render.expr n p (CTree.bin o (.lit b) c).wax =
      .ok (Render.paren (decide (Render.pPostfix < p))
        (String.ofList (recvText t b) ++ "." ++ rotName o ++ "(" ++ s ++ ")")) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRender.render_rot_lit n p t o hr b c s hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
