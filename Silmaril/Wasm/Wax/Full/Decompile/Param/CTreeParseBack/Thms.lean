module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse.Thms

/-! # `Task.parseCTree` holds for every constant tree

This discharges the receiver premise `RecvOK t` of `CTreeExprParse` (item 3, #9060) with the
parser lane's `CTreeRecvParse.operand_recvKinds` (item 2, #9050). That theorem is the agreed
seam word for word, so the composition takes one line. What follows needs no premises:
* `recvOK`: the receiver premise holds for both integer types.
* `expr_ctreeKinds_all`: the precedence theorem. Production `Parse.expr` at level `p ≤ 13` reads
  `LexInt.ctreeKinds p c` and returns `c.wax` up to locations, at fuel
  `n + 16 * c.csize + 16`.
* `parseTokens_ctreeModKinds`: every token array of kinds `LexInt.ctreeModKinds t c` parses,
  through production `parseTokens`, to `ctreeAst t c` up to locations.
* `parseCTree_holds`: **`Task.parseCTree t c`**, for every integer type `t` and every constant
  tree `c`.

This is parsing at the token level only. `Task.lowerCTree`, lexing, name resolution and bytes
are separate, and no new proof is added here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.LexInt

/-- The receiver premise holds, by `CTreeRecvParse.operand_recvKinds`. -/
theorem recvOK (t : Silmaril.Wasm.IntType) : RecvOK t :=
  fun h => CTreeRecvParse.operand_recvKinds h

/-- **The precedence theorem for constant trees**, with no premise. -/
theorem expr_ctreeKinds_all {t : Silmaril.Wasm.IntType} {ts : Array LToken} (c : CTree t)
    (n p : Nat) (u : Token) (r : List Token) (i : Nat) (hp : p ≤ 13)
    (h : (KL ts).drop i = ctreeKinds p c ++ u :: r) (hu : Stops p u) :
    ∃ x k, frun (expr ts (n + 16 * c.csize + 16) p false) i =
        .ok ((x, k), i + (ctreeKinds p c).length) ∧
      relocInstr Loc.dummy x = c.wax ∧ (k = .plain ∨ k = .call) :=
  CTreeExprParse.expr_ctreeKinds (recvOK t) c n p u r i hp h hu

/-- **The constant-tree module parses back, up to locations**, with no premise. -/
theorem parseTokens_ctreeModKinds {t : Silmaril.Wasm.IntType} {ts : Array LToken} (c : CTree t)
    (h : ts.toList.map (·.tok) = ctreeModKinds t c) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (ctreeAst t c) :=
  CTreeExprParse.parseTokens_ctree_of (recvOK t) c h

/-- **`Task.parseCTree` holds** for every integer type and every constant tree. -/
theorem parseCTree_holds (t : Silmaril.Wasm.IntType) (c : CTree t) : Task.parseCTree t c :=
  CTreeExprParse.parseCTree_of (recvOK t) c

end Silmaril.Wasm.Wax.Full.Decompile.Param
