module

public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit

/-! # Render → lex for a constant leaf

For every integer type `t`, every bit pattern `b : BitVec t.width` and every precedence `p`:

* `render_litWax`: the production renderer prints `litWax t b` (the decompiler's constant, #8669)
  as `leafText t p b`, at any indentation;
* `seg_signed`: an optional `-` and the decimal digits of `|b.toInt|` (`signedChars b`), followed
  by any scalar that ends an `INT` token (`IntStop`), are read by production `Lex.run` as one run
  segment of kinds `signedKinds b`. This is the reusable sign-and-digits segment;
* `seg_leaf`: the whole rendered leaf, followed by a `LeafFollow` scalar, is read as
  `leafKinds t p b`. This includes the negative operand (`-` then `INT`), the
  parenthesized negative literal at `p > 12`, and the parenthesized `i64` ascription.

`LeafFollow` is one of the four expression followers (a space, `)`, `.`, `;`), with `.` allowed
only after a parenthesized leaf. The exclusion has a bare-text lexer counterexample: production
`lex` reads the text `5.rotl` as the float `5.` followed by `rotl`. That is a fact about the
grammar and the standalone leaf text. It is not a claim about how a complete method receiver is
rendered, which the surrounding `structGet` rendering decides. Nothing here is a parser lemma or a
full `CTree` read-back claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Render** a constant leaf. -/
theorem render_litWax (n p : Nat) (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Render.expr n p (litWax t b) = .ok (String.ofList (leafText t p b)) :=
  Proofs.Wasm.Wax.Full.LexInt.Lit.render_litWax n p t b

/-- **Lex** a sign and digits before any `INT` stop scalar. -/
theorem seg_signed {w : Nat} (b : BitVec w) {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ signedChars b ++ c :: post) (hc : IntStop c) :
    RunSeg src pre.length (pre.length + (signedChars b).length) (if litNeg b then 2 else 1)
      (signedKinds b) :=
  Proofs.Wasm.Wax.Full.LexInt.Lit.seg_signed b h hc

/-- **Lex** a rendered constant leaf before a `LeafFollow` scalar. -/
theorem seg_leaf (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width) {src : LexSource}
    {pre post : List Char} {c : Char} (h : src.chars.toList = pre ++ leafText t p b ++ c :: post)
    (hc : LeafFollow t p b c) :
    ∃ n, RunSeg src pre.length (pre.length + (leafText t p b).length) n (leafKinds t p b) :=
  Proofs.Wasm.Wax.Full.LexInt.Lit.seg_leaf t p b h hc

end Silmaril.Wasm.Wax.Full.LexInt
