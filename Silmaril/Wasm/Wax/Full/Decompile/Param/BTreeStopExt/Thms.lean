module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeStopExt

/-! # `BTree` expressions read up to `=>`, `{` or `else` (token level)

`EBlock`'s parse claim (`EBlockParse.ExprClaim`, as generalized by #9515) reads a `BTree` printed
at level `p` up to a follower `u` with `Stops p u`. For an `if` condition the follower is `=>`,
which `Stops` excludes. This topic restates the claim with `StopsExt p u` (#9513), so that a
`BTree` condition `C` in `if C => T { … }` is read by production `expr`.

* `frun_expr_bTree_ext`: suppose the token kinds at `i` are `e.kinds t p ++ u :: r` and
  `StopsExt p u` holds. Then production `expr ts (n + 64 * e.size) p false` reads exactly
  `e.kinds t p` to an instruction relocating to `e.wax t`. When `e.lead = false`, the reported
  kind is `.plain` or `.call`.
  * **Mode:** `false`. **Level:** any `p`. **Suffix after `u`:** arbitrary.
  * **Fuel:** `n + 64 * e.size`, the same as `EBlockParse.frun_b`.
  * **Trees:** every `BTree`, as for #9515's claim. No `NoRot` premise is needed: the proof adds
    no rotation-specific step, since rotations are `.name`/call items of the shared operator loop.

**Proof.** The same strong induction as `EBlockParse.frun_b`, with these changes:
* operands recurse into this claim, since the last operand of a chain ends at the outer follower;
* blocks are `frun_b`'s `BlockClaim`, unchanged, since a block body ends at `;`;
* the chain condition is `ChainOkExt`;
* the operator loop is `ExprStopExt.frun_exprTail_items_any_ext`;
* the final stop is `ExprStopExt.exprTail_stopsExt`.

`EBlockParse`'s helpers (`split`, `kinds_split`, `wax_split`, `split_prim`, `kinds_paren` and the
rest) are reused read-only. No `EBlock` file is changed.

**Bounds.** Token level only: there is no lexer, render or text statement, and no change to
parser behaviour. This is the condition cursor for the `IteTop` parser proof (`parseTokens_i`),
not that proof itself.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeStopExt

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **A `BTree` read up to a `StopsExt` follower** (`=>`, `{`, `else`, or any `Stops` token). -/
theorem frun_expr_bTree_ext (t : IntType) {ts : Array LToken} (e : BTree) (n p : Nat)
    (u : Token) (r : List Token) (i : Nat) (h : (KL ts).drop i = e.kinds t p ++ u :: r)
    (hu : StopsExt p u) :
    ∃ x k, frun (expr ts (n + 64 * e.size) p false) i = .ok ((x, k), i + (e.kinds t p).length) ∧
      relocInstr Loc.dummy x = e.wax t ∧ (e.lead = false → k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeStopExt.frun_expr_bTree_ext t e n p u r i h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeStopExt
