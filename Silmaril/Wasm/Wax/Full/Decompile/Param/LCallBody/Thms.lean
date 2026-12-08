module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallBody

@[expose] public section

/-! # Typed lowering of `LCTree` bodies, `Task.lcFnBodies`, and production lowering of `lcAst`

**The traversal** (`LCTree.lowerAt_lowTyped`). If every local `x_k`, `k < n`, is bound to itself
in the lowering state and the remap is the identity, a `LowTyped` body of `e : LCTree t n`
lowers to `e.tcode` at every fuel `≥ e.depth + 2`, and the state is unchanged.

**The bridge** (`LCTree.lowTyped_typedAt`). Elaboration's typed tree `e.typedAt i k` of a shaped,
hint-free source is `LowTyped` under a store satisfying `StoreInv … base (kVal t)` that holds the
tree's cells, numbered from `k ≥ base`.

**The per-function obligation** (`lcFnBodies_of`). `Task.lcFnBodies fs` (`LCallLower.Defs`)
holds given:
* `lcCallsOk fs`: every call target exists and has the caller's width. This is the source-level
  typing condition: elaboration checks each call against the callee's signature `(t, t) → t`;
* `lcDepth fs + 3 ≤ Elab.dispatchFuel`, a structural depth bound. This is **the remaining
  production dispatch-fuel bound, to drop when a fuel-free production dispatcher entry
  lands**: production runs both its elaboration and lowering dispatchers at the fixed
  `100000`, one unit per operator level, two per call level, `litDepth` per literal, and three
  for a write's statement, check and value levels. Lowering needs
  `depth + 2 ≤ Lower.dispatchFuel`, implied as `depth ≤ elabDepth`. There is no caller fuel
  parameter and no cap of our own.

Per function, the located body (relocating to `lcWax f`) splits into `let` declarations, writes
and the value. Production `elabFuncWith` gives the typed declarations, writes and value
(`elabFuncWith_lc`). Production `lowerWith` from the entry state gives no code for the
declarations and allocates the declared locals (`mapM_dDecls_entry`), then each write's value
code and `local.set`, then the value's code: exactly `lcTcode f`, with exactly
`locLocals f.t f.nl` allocated.

**The module** (`lowerModule_lcAst`). Production `Lower.lowerModule` returns exactly
`multiLowered (lcFns fs)` on every module equal to `lcAst fs` up to locations, given distinct
export names, `lcCallsOk fs` and the depth bound. No production code is changed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The traversal**: a `LowTyped` body lowers to the tree's code, state unchanged, at every
fuel `n ≥ e.depth + 2`. -/
theorem LCTree.lowerAt_lowTyped {m : Nat} (L : Lower.GC.LEnv) (T : Typing) (st : Lower.LState)
    (hloc : ∀ k : Fin m,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {e : LCTree t m}
    {ti : TypedInstr} (hty : LCTree.LowTyped T t e ti) (n : Nat) (hn : e.depth + 2 ≤ n) :
    ((Lower.lowerAt (Lower.lanesWith L) n ti).run T).run st = .ok (e.tcode, st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallBody.lowerAt_lowTyped L T st hloc hremap hty n hn

/-- **Elaboration's typed tree is `LowTyped`.** -/
theorem LCTree.lowTyped_typedAt {t : Silmaril.Wasm.IntType} {m : Nat} (T : Typing) (base : Nat)
    (hi : StoreInv T.store base (kVal t)) {e : LCTree t m} {i : Instr Loc}
    (hs : e.Shaped i) (hh : e.NoHints i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + e.cellCount ≤ T.store.nodes.size) :
    LCTree.LowTyped T t e (e.typedAt i k) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallBody.lowTyped_typedAt T base hi hs hh k hbase hsize

/-- **`Task.lcFnBodies`**, from well-typed calls and the structural depth bound. `hd` is the
remaining production dispatch-fuel bound, to drop when a fuel-free production dispatcher entry
lands. -/
theorem lcFnBodies_of (fs : List (String × LCFn)) (hc : lcCallsOk fs = true)
    (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) : Task.lcFnBodies fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallBody.lcFnBodies_of fs hc hd

/-- **Production lowering of `lcAst fs`**, at every location, from distinct export names,
well-typed calls and the structural depth bound. `hd` is the remaining production
dispatch-fuel bound, to drop when a fuel-free production dispatcher entry lands. -/
theorem lowerModule_lcAst (fs : List (String × LCFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hc : lcCallsOk fs = true) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) :
    ∀ p, SameUpToLoc p (lcAst fs) → Lower.lowerModule p = .ok (multiLowered (lcFns fs)) :=
  lowerModule_lcAst_of_task fs hnd (lcFnBodies_of fs hc hd)

end Silmaril.Wasm.Wax.Full.Decompile.Param
