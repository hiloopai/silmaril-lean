module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Elab.Total.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesElabTotal

/-! # Production elaboration of located `KTree` bodies at any depth

`KTreesBodyElab`'s elaboration results hold without a depth bound. Production `elabAt` uses a
syntax-derived budget when its fuel runs out (`Elab.Total`). Recursive calls in the `KTree`
induction stay in the class below and strictly decrease `nestDepth` with one exception.
Checking calls plain elaboration on the same instruction at equal depth, as allowed by `hstepC`.

* the class is the shaped trees with in-range calls, and the **literal cores** `n` / `-n` that a
  literal's step elaborates (an `i64` literal ascribes its core; a negation elaborates `n`);
* a parameter read and `n` do not recurse; `-n` recurses on `n`, `(v : i64)` on `v` (every lane
  declines the ascription), `a op b` on `a` and `b`, a rotation `a.rotl(b)` on `a` (a grandchild)
  and `b`, and a direct call `f_j(a, b)` on its arguments in check position (the callee is not
  elaborated; no local is named `f_j`);
* the check position elaborates the **same** instruction, then checks it, which settles a
  flexible literal's cell.

The induction (`Elab.elabAt_induction` along `nestDepth`) carries `KTree.elabAt_shaped`'s
conclusion, including the store frame that keeps an operand's typing across its sibling's
elaboration. The step lemmas hold for any recursion (`KTreesDescent`).

* `KTree.elabAt_shaped_total`: `elabAt` at **every** fuel `n`, including below the depth.
* `KTree.elabWith_shaped_total`: production `elabWith`.
* `KTree.elabFuncWith_shaped_total`, `kfnElabs_all_total`: the function entry and the driver's
  per-function premise, with `kfnElabs_all`'s premises except the depth bound.

These results are local to `KTree` elaboration. `Lower.Total.lowerAt_lanesWith` establishes
fuel independence for registered lowering lanes. `KTreesLowerBridge` retains its elaboration
depth premise and `KTreesPipeline` its separate lowering depth premise. This topic proves no
descent or adequacy result for the full set of registered elaboration lanes. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

variable {t : Silmaril.Wasm.IntType}

/-- **The dispatcher on a shaped tree, at every fuel.** -/
theorem KTree.elabAt_shaped_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) (n : Nat)
    (s : State) (hs : LocalsTyped s (kVal t)) (hds : StoreDesc s.store)
    (hnl : ∀ j, s.locals.lookup (Convert.funcName j) = none) :
    ∃ st', ((elabAt (configWith fr false) n i).run env).run s =
        .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + c.cellCount ∧
      StoreInvS st' s.store.nodes.size (kVal t) [st'.find (c.cell s.store.nodes.size)] ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesElabTotal.elabAt_shaped_total fr env ws hsig hsh hc
    n s ⟨hs, hds, hnl⟩

/-- **Production `elabWith` on a shaped tree of any depth.** -/
theorem KTree.elabWith_shaped_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true)
    (s : State) (hs : LocalsTyped s (kVal t)) (hds : StoreDesc s.store)
    (hnl : ∀ j, s.locals.lookup (Convert.funcName j) = none) :
    ∃ st', ((elabWith (configWith fr false) i).run env).run s =
        .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + c.cellCount ∧
      StoreInvS st' s.store.nodes.size (kVal t) [st'.find (c.cell s.store.nodes.size)] ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  KTree.elabAt_shaped_total fr env ws hsig hsh hc dispatchFuel s hs hds hnl

/-- **The function entry**, at any depth. -/
theorem KTree.elabFuncWith_shaped_total (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([c.typedAt i 3], st) ∧
      st.nodes.size = 3 + c.cellCount ∧ StoreInv st 3 (kVal t) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal t))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesElabTotal.elabFuncWith_shaped_total fr fenv ws hsig
    hsh hc loc x0 x1 hx0 hx1

/-- **Every function field elaborates**, given `callsOk` and plain trees, at any depth. -/
theorem kfnElabs_all_total (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (hB : BodiesOk fs Ls)
    (hcalls : callsOk fs = true) :
    ∀ y ∈ fs.zipIdx.zip Ls, ∃ ib st, y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2
        [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesElabTotal.kfnElabs_all_total fr fs T0 T1 Ls hlen hB
    hcalls

end Silmaril.Wasm.Wax.Full.Decompile.Param
