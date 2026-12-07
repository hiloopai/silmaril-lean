module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGcDeclineI64

/-! # The production gc lane declines the generated `i64` literal cast

* `gcLane_decline_i64Lit_uncond`: on the generated `i64` body `i64LitAt b lo lop li lc`, i.e.
  `(intLitAt64 b lo lop li : i64)` at the cast location `lc`, the production `GC.lane` returns
  `.ok (none, st)` with the state unchanged. It holds for any hooks, environment and state,
  every `b : BitVec 64` and independent locations, and has **no premise**.
* `claim_i64Lit`: `GC.claim?` declines that node, for any gc environment and recursion. It is
  provable since #8969 made `claim?` total: the partial `construct?` is entered only on
  `constructForm` forms, and the cast matches none of `claim?`'s remaining arms.
* `gcLane_decline_i64Lit`: the earlier form (#8965), conditional on `hclaim`, the statement of
  `claim_i64Lit` at this node. It is kept unchanged.

The lane's guards decline as follows:
* `memoryReceiver?`, `arrayMethod?` and `elabBranch?` fail their first match on a `.cast`;
* the lane's own `match` sends `.cast _ (.ascribed _)` to `none`, because only a `.signedtype`
  target reaches `tentativelySigned`;
* `elab?`'s ascription arm declines, because the operand is not a hole and `refTarget lc .i64`
  is `none` in every environment.

This is one lane of the cast dispatch in `elabDescWith`'s offer loop. The other lanes, the loop,
the elaboration witness and the dispatcher belong to the elaboration lane (87f27c86). Nothing in
the pipeline or the dispatcher is touched.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem gcLane_decline_i64Lit (h : Hooks) (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc)
    (hclaim : GC.claim? (GC.GCEnv.ofModuleEnv env false) h.elabInstr (i64LitAt b lo lop li lc) =
      none) :
    (((GC.lane false).run h (i64LitAt b lo lop li lc)).run env).run st = .ok (none, st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GcDeclineI64.gcLane_decline_i64Lit h env st b lo lop li lc
    hclaim

theorem claim_i64Lit (G : GC.GCEnv) (recur : GC.Recur) (b : BitVec 64) (lo lop li lc : Loc) :
    GC.claim? G recur (i64LitAt b lo lop li lc) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GcDeclineI64.claim_i64Lit G recur b lo lop li lc

theorem gcLane_decline_i64Lit_uncond (h : Hooks) (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc) :
    (((GC.lane false).run h (i64LitAt b lo lop li lc)).run env).run st = .ok (none, st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GcDeclineI64.gcLane_decline_i64Lit_uncond h env st b lo lop
    li lc

end Silmaril.Wasm.Wax.Full.Decompile.Param
