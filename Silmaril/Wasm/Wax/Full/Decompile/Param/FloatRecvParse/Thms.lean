module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatRecvParse

/-! # Float method receivers in the production parser

A float binary operator rendered as a method (`a.min(b)`, `a.max(b)`, `a.copysign(b)`; `fbinWax`)
prints a constant receiver at `Render.pPostfix`, so its tokens are
`fleafKinds t Render.pPostfix b`:
* `(±mag : f32)` at `f32`;
* `(-mag)` for a negative `f64`;
* a bare `mag` for a nonnegative `f64`: `0x1.8p+0.min(…)`, `inf.min(…)`, `nan:0x….min(…)`.

`operand_frecv`: production `operand` reads that receiver as `floatWax t b`, up to locations.
* It holds before **any** token. There is no follower condition, unlike
  `FloatLeafParse.operand_fleafKinds`, whose unparenthesized form needs `Stops 13`, and `.` is
  not one.
* The cursor, locations and suffix are arbitrary. The fuel is `n + 6`.
* It holds for every bit pattern.

This is the float counterpart of `CTreeRecvParse.operand_recvKinds` (#9050). The
`.ident (min | max | copysign) :: .lparen …` postfix belongs to the `ETree` precedence induction,
which this topic does not cover. A lexer segment for a bare `f64` magnitude before `.` (the
`FloatStop` variant) is the lexer lane's. This is parsing only, with no typing claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatRecvParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **A float method receiver**, before any token. -/
theorem operand_frecv (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)
    {ts : Array LToken} {i n : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = fleafKinds t Render.pPostfix b ++ u :: r) :
    ∃ x, frun (operand ts (n + 6)) i =
        .ok ((x, .plain), i + (fleafKinds t Render.pPostfix b).length) ∧
      relocInstr Loc.dummy x = floatWax t b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatRecvParse.frun_operand_frecv t b h

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatRecvParse
