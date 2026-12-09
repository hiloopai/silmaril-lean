module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLeafParse

/-! # A constant leaf at every precedence level, read back by production `operand`

This is the leaf step toward `Task.parseCTree`: the constant leaves of the token model
`LexInt.ctreeKinds`. A literal leaf at precedence level `p` is rendered and lexed as
`LexInt.leafKinds t p b`, which takes one of four shapes:
* a nonnegative `i32`: `n`;
* a negative `i32` at level `p ≤ 12`: `- n`, unparenthesized;
* a negative `i32` at level `p > 12`: `( - n )`. No earlier lemma covers this shape;
* an `i64`, at every level: `( [-] n : i64 )`.

**`operand_leafKinds`.** For every type `t`, level `p` and bit pattern `b`, production
`Parse.operand` consumes exactly `leafKinds t p b` and returns `litWax t b` up to locations.
* Token locations and the cursor are arbitrary, and so is the suffix after the follower `u`.
* Only the unparenthesized form constrains `u`: it must stop the unary-minus operand, which is
  `Stops 13 u`. Any binary operator of the enclosing tree, or a terminator, does. `stops_mono`
  lifts the `Stops p u` that a caller has at a lower level.
* The fuel is `n + 6` for every `n`.

The merged `CTreeParse` lemmas cover the level-`0` shapes with a terminator follower. This
generalizes them, reusing `expr_i32_neg_lit`, `operand_ascribed` and the `i64` colon lemmas.
The negative `i32` within a tree needs `exprTail` to stop at `Stops 13` rather than `Stops 0`.

**Not covered here.** The constant receiver `recvKinds` before `.rotl(` / `.rotr(`, the precedence
theorem over `CTree`, and the module-level composition that would close `Task.parseCTree`. No
production parser, lexer or renderer is changed, and the grammar is not reduced.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

/-- **A constant leaf at every level.** Production `operand` reads `leafKinds t p b` as
`litWax t b`, up to locations. -/
theorem operand_leafKinds (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width)
    {ts : Array LToken} {i n : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = leafKinds t p b ++ u :: r)
    (hu : leafParen t p b = false → Stops 13 u) :
    ∃ x, frun (operand ts (n + 6)) i = .ok ((x, .plain), i + (leafKinds t p b).length) ∧
      relocInstr Loc.dummy x = litWax t b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.frun_operand_leafKinds t p b h hu

/-- `exprTail` at minimum level `mp` stops at any `Stops mp` token. -/
theorem exprTail_stops_at {ts : Array LToken} {i n mp : Nat} {s : Nat}
    {lhs : Instr Loc} {k : Kind} {u : Token} {r : List Token}
    (h : (KL ts).drop i = u :: r) (hu : Stops mp u) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.frun_exprTail_stops_at h hu

/-- The production parenthesized operand `( e )`, for any inner expression parsed up to `)`. -/
theorem operand_paren_any {ts : Array LToken} {i j n : Nat} {r₀ rest : List Token}
    {x : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = .lparen :: r₀)
    (he : frun (expr ts n 0 false) (i + 1) = .ok ((x, k), j))
    (hj : (KL ts).drop j = .rparen :: rest) :
    frun (operand ts (n + 1)) i = .ok ((x, .plain), j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.frun_operand_paren_any h he hj

/-- `Stops` is monotone in the level. -/
theorem stops_mono {p q : Nat} {u : Token} (hpq : p ≤ q) (h : Stops p u) : Stops q u :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.stops_mono hpq h

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse
