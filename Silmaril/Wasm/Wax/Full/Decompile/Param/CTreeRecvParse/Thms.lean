module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeRecvParse

/-! # Constant rotate receivers in the production parser

This is item 2 of the `Task.parseCTree` plan on #8735. A rotation whose left operand is a constant
renders that constant as a receiver, `LexInt.recvKinds t b`, before `.rotl(` or `.rotr(`:
* `( n )` or `( - n )` at `i32`;
* `( n : i64 )` or `( - n : i64 )` at `i64`.

The receiver is always parenthesized.

`operand_recvKinds`: production `operand` reads `recvKinds t b` as `litWax t b`, up to locations.
* The cursor, token locations and the suffix `u :: r` are arbitrary, with no follower condition.
  In the rotation case `u` is `.dot`.
* The fuel is `n + 6` for every `n`.
* The shape, fuel and relocation target are those of `CTreeLeafParse.operand_leafKinds`.

The `.dot :: .ident (rotName o) :: .lparen …` continuation belongs to the `exprTail` step of the
whole-`CTree` induction (item 3), which this topic does not cover. This is parsing only, with no
typing or resolution claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

/-- **A constant rotate receiver.** Production `operand` reads `recvKinds t b` as `litWax t b`,
before any token. -/
theorem operand_recvKinds {ts : Array LToken} {i n : Nat} {t : Silmaril.Wasm.IntType}
    {b : BitVec t.width} {u : Token} {r : List Token}
    (h : (KL ts).drop i = recvKinds t b ++ u :: r) :
    ∃ x, frun (operand ts (n + 6)) i = .ok ((x, .plain), i + (recvKinds t b).length) ∧
      relocInstr Loc.dummy x = litWax t b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse.frun_operand_recvKinds h

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse
