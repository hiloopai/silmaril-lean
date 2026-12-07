module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGcDeclineI64

/-! # The production gc lane declines the generated `i64` literal cast, conditional on `hclaim`

**This is a conditional theorem.** It assumes `hclaim : GC.claim? … (i64LitAt …) = none`, which
the kernel cannot evaluate because `GC.claim?` is a `partial def`. Executable evidence does not
discharge it.

`gcLane_decline_i64Lit`: assuming `hclaim`, on the generated `i64` body `i64LitAt b lo lop li lc`, i.e.
`(intLitAt64 b lo lop li : i64)` at the cast location `lc`, the production `GC.lane` returns
`.ok (none, st)` with the state unchanged. It holds for any hooks, any environment, any state,
every `b : BitVec 64` and independent locations.

The lane's guards decline as follows:
* `memoryReceiver?`, `arrayMethod?` and `elabBranch?` fail their first match on a `.cast`;
* the lane's own `match` sends `.cast _ (.ascribed _)` to `none`, because only a `.signedtype`
  target reaches `tentativelySigned`;
* `elab?`'s ascription arm declines, because the operand is not a hole and
  `refTarget lc .i64` is `none` in every environment (`resolveValType_i64`).

**The one hypothesis, `hclaim`:** `GC.claim? G h.elabInstr (i64LitAt …) = none`. It is needed
because `elab?` first calls `GC.claim?`, which is a `partial def`. Its value is opaque to the
kernel, so no equation for it is provable. The hypothesis is about this exact node only. The
production evaluation (`#eval`) declines it, with the store, labels and returns unchanged, for
v ∈ {7, 0, −1, 2⁶³−1, −2⁶³} at the real `constI64Env`, `mkHooks` config and distinct locations.
Removing it needs a total syntactic gate before `claim?`, like `constructForm` for `construct?`.
That would be a production change, and is not made here.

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

end Silmaril.Wasm.Wax.Full.Decompile.Param
