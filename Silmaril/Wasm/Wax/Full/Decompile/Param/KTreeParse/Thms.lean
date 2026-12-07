module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeExprParse

/-! # Production parse-back of every rendered constant tree with direct calls

**`expr_ktreeKinds`.** For every integer type and every `KTree` (#8720), production `Parse.expr`
at minimum level `p ≤ 13` reads the token model `ktreeKinds p c` and returns `KTree.wax c` up to
locations.
* `KTree.wax c` covers parameters; constants in all four printed leaf shapes; all fifteen integer
  operators with their levels and left associativity; rotations, including constant receivers;
  and direct calls `f_j(a, b)` in any position (operands, rotation receivers and arguments, and
  inside other calls).
* Token locations are arbitrary, and so is the suffix after the follower `u`. `u` must satisfy
  `Stops p u`.
* The fuel is `n + 16 * c.ksize + 16`, for every `n`.

**How.** This is the shared operator loop (`ExprLoop`), now with a multi-argument call item. The
call's arguments go through production `argList`, by `ArgListParse.argList_seq`. Constants and
constant receivers use `CTreeLeafParse.operand_leafKinds` and `CTreeRecvParse.operand_recvKinds`.

**What is proved and what is only tested.** The theorem is about the token model `ktreeKinds`.
That production render followed by `lex` produces exactly these tokens is checked by
`KTreeParse.Tests` on samples, as executable evidence. It is not proved here.

**Not covered.** Render and lexer proofs, the multi-function module (`ktreesAst`), lowering,
and bytes.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Parse-back of constant trees with direct calls**, at every level `p ≤ 13`. -/
theorem expr_ktreeKinds {t : Silmaril.Wasm.IntType} {ts : Array LToken} (c : KTree t)
    (n p : Nat) (u : Token) (r : List Token) (i : Nat) (hp : p ≤ 13)
    (h : (KL ts).drop i = ktreeKinds p c ++ u :: r) (hu : Stops p u) :
    ∃ x k, frun (expr ts (n + 16 * c.ksize + 16) p false) i =
        .ok ((x, k), i + (ktreeKinds p c).length) ∧
      relocInstr Loc.dummy x = c.wax ∧ (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreeExprParse.frun_expr_ktree c.ksize c (le_refl _)
    n p u r i hp h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse
