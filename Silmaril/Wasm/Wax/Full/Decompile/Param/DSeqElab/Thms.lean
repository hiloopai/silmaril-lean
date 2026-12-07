module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedInt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab

@[expose] public section

/-! # Declared locals: the production function body, elaborated and lowered

This is the third stage toward `Task.lowerD`. A `DFn` body is `ds ++ js ++ [jr]`:
* `ds`: the declarations `let x_k: T;`, `k = 2, …, nl + 1` (`DeclShaped`);
* `js`: the writes `x_k = v`, each to a local `k < 2 + nl` (`OpTree.SetLocal`);
* `jr`: the read `x_r`, `r < 2 + nl` (`GetLocal`).

All source locations are arbitrary.

* `seqWith_d`: **the statement sequencer.** Production `seqWith (elabWith (configWith fr cd))`
  returns:
  * the typed declarations, the typed writes `dTypedSets ws js (c + nl)` and the typed read;
  * the read's cell as the only stack entry;
  * a reachable end.

  Starting from `DInv t 2 base s` (no uninitialized cell, the region from `base` holding `T`, the
  parameters bound), the store grows by `nl + dLeaves ws + 1` and keeps `StoreInv` from `base`.
  Each declaration adds a fresh cell bound to `x_k`; integer locals have a default value, so
  nothing is ever uninitialized and every read is allowed.
* `elabFuncWith_d`: **the function.** `Elab.run` of production `elabFuncWith` with parameters
  `x_0, x_1 : t` and result `t` returns
  `ds.map typedDeclAt ++ dTypedSets ws js (3 + nl) ++ [typedGetAt jr (3 + nl + dLeaves ws)]`.
* `mapM_d_code`: **the lowering.** From the function-entry state of `treeSign t`, production
  `lowerWith` maps the declarations to no code (allocating `x_2, …, x_{nl+1}` unrenamed, #9313),
  each write to `tcode ++ [local.set $x_k]`, and the read to `local.get $x_r`. The final state is
  `declsFrom …`, whose allocated locals are `dLocals`'s shape.

**Fuel.** A write's value needs `depth ≤ 99997` to elaborate and `< 99999` to lower. The
production fuel is `100000`.

**Not covered here:** `Task.lowerD` through the module driver (`DLowerAt`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **The statement sequencer on a declared-local body.** -/
theorem seqWith_d (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × OpTree)) (r : Nat)
    (ds js : List (Instr Loc)) (jr : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hr : r < 2 + nl)
    (hjr : GetLocal r jr)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (base : Nat)
    (s : State) (hI : DInv t 2 base s) :
    ∃ σ', ((seqWith (elabWith (configWith fr cd)) (ds ++ js ++ [jr]) tr).run env).run s =
        .ok ((ds.map typedDeclAt ++ dTypedSets ws js (s.store.nodes.size + nl) ++
            [typedGetAt jr (s.store.nodes.size + nl + dLeaves ws)],
          #[s.store.nodes.size + nl + dLeaves ws], true), σ') ∧
      σ'.store.nodes.size = s.store.nodes.size + nl + dLeaves ws + 1 ∧
      StoreInv σ'.store base (dInvT t) ∧ Ext s.store σ'.store ∧
      σ'.store.get (s.store.nodes.size + nl + dLeaves ws) = .valtype (dInvT t) ∧
      σ'.labels = s.labels :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab.seqWith_d fr cd env t nl ws r ds js jr hds hjs hw
    hr hjr tr base s hI

/-- **The production function elaboration** of a declared-local body. -/
theorem elabFuncWith_d (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × OpTree)) (r : Nat)
    (ds js : List (Instr Loc)) (jr : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hr : r < 2 + nl)
    (hjr : GetLocal r jr)
    (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [jr]) loc none) =
        .ok (ds.map typedDeclAt ++ dTypedSets ws js (3 + nl) ++
          [typedGetAt jr (3 + nl + dLeaves ws)], st) ∧
      st.nodes.size = 3 + nl + dLeaves ws + 1 ∧ StoreInv st 3 (dInvT t) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab.elabFuncWith_d fr cd fenv t nl ws r ds js jr hds
    hjs hw hr hjr loc x0 x1 hx0 hx1

/-- **Lowering the typed declared-local body** from the function-entry state. -/
theorem mapM_d_code (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × OpTree)) (r : Nat)
    (ds js : List (Instr Loc)) (jr : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth < 99999) (hr : r < 2 + nl) (hjr : GetLocal r jr)
    (hinv : StoreInv S 3 (dInvT t)) (hsize : 3 + nl + dLeaves ws ≤ S.nodes.size) :
    (((ds.map typedDeclAt ++ dTypedSets ws js (3 + nl) ++
        [typedGetAt jr (3 + nl + dLeaves ws)]).mapM (Lower.lowerWith lanes)).run ⟨S, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ds.map (fun _ => []) ++ (ws.map (fun w => w.2.tcode t ++
            [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++
          [[.localGet (.id (Convert.localName r))]]),
        declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t) (dDeclIdx nl)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab.mapM_d_code lanes S info t nl ws r ds js jr hds
    hjs hw hr hjr hinv hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
