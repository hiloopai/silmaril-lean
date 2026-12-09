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

**The per-function obligation** (`lcFnBodies_total`). `lcCallsOk fs` requires that every
target exists and has the caller's width. Production elaboration (`elabFuncWith_lc_total`)
returns the typed declarations, writes and value at arbitrary depth. Lowering allocates
exactly `locLocals f.t f.nl` and emits `lcTcode f`. For the registered lanes,
`Lower.Total.lowerAt_lanesWith` transports the traversal at the tree's own depth plus
two to production `lowerWith`.

**The module** (`lowerModule_lcAst_total`). Distinct export names and `lcCallsOk fs`
suffice for every module equal to `lcAst fs` up to locations. `LCFn.bounded` retains the
local-count condition `2 + nl < 2 ^ 32`. It does not bound expression nesting.
The earlier statements with `hd` remain available for existing callers. -/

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

/-- Well-typed direct calls suffice for the production body obligation at every depth. -/
theorem lcFnBodies_total (fs : List (String × LCFn)) (hc : lcCallsOk fs = true) :
    Task.lcFnBodies fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallBody.lcFnBodies_total fs hc

/-- Production lowering of `lcAst fs` at arbitrary locations and expression depths. -/
theorem lowerModule_lcAst_total (fs : List (String × LCFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hc : lcCallsOk fs = true) :
    ∀ p, SameUpToLoc p (lcAst fs) → Lower.lowerModule p = .ok (multiLowered (lcFns fs)) :=
  lowerModule_lcAst_of_task fs hnd (lcFnBodies_total fs hc)

/-- Compatibility with the earlier depth-bounded body statement. -/
theorem lcFnBodies_of (fs : List (String × LCFn)) (hc : lcCallsOk fs = true)
    (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) : Task.lcFnBodies fs := by
  have _ := hd
  exact lcFnBodies_total fs hc

/-- Compatibility with the earlier depth-bounded module statement. -/
theorem lowerModule_lcAst (fs : List (String × LCFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hc : lcCallsOk fs = true) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) :
    ∀ p, SameUpToLoc p (lcAst fs) → Lower.lowerModule p = .ok (multiLowered (lcFns fs)) := by
  have _ := hd
  exact lowerModule_lcAst_total fs hnd hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
