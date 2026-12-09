module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallLower

@[expose] public section

/-! # Production lowering of the `LCall` module, from the per-function body obligation

**The theorem** (`lowerModule_lcAst_of_task`). Production `Lower.lowerModule` returns exactly
`multiLowered (lcFns fs)` on every module `p` equal to `lcAst fs` (`LCallAst`) up to locations.
This is the `Task.lowerLC fs` seam of `CExprLCall`, stated directly. Its premises:
* **distinct export names** `(fs.map Prod.fst).Nodup`. Production `checkModule` rejects a
  repeated export name;
* **`Task.lcFnBodies fs`, the remaining per-function piece** (`LCallLower.Defs`). For each function
  at each location record: production elaboration of its located body, then production
  `lowerWith` on the typed body from the production entry state, give code flattening to exactly
  `lcTcode f` with exactly the declared locals `locLocals f.t f.nl` allocated. It is a statement
  about one function's elaboration and typed-body lowering, not a `lowerModule` equality.

**Proved here, at every location:**
* **inversion** (`lcAstAt_of_sameUpToLoc`). `p` is the merged located module `ktreesAstAt` at the
  widths and names of `lcFns fs`, with bodies relocating to `lcWax f`;
* **every module stage**, reusing the body-independent `KTreesLower*` headers: splices,
  checks, conditionals, environment, both field passes and the post-pass. The post-pass needs
  only that every instruction of `lcTcode f` is a leaf (`local.get`, `local.set`, `const`, an
  operator or a direct `call`): no type reference and no `ref.func`;
* **`lowerFuncWith`** with declared locals (`mFnLowers_of`). From the typed-body lowering, it
  returns `mfnLowered i f.toM name`, the field `multiLowered` lists.

**Not here: discharging `Task.lcFnBodies`.** That is production elaboration of a body with `let`
declarations, writes `x_k = e` and a value, over `LCTree` expressions with declared locals,
literals, operators (rotations included) and direct calls, then their typed lowering. It is
where the remaining premises belong: `lcCallsOk fs`, and the structural depth bound of every tree
against production's own `Elab.dispatchFuel`/`Lower.dispatchFuel`. That bound is **the remaining
production dispatch-fuel bound, to drop when a fuel-free production dispatcher entry
lands**: production runs both dispatchers at the fixed `100000`, and `KTreesLowerPasses`
records that the analogous statement is false for deep enough trees. No caller fuel parameter
and no cap of our own appear. No production code is changed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Inversion**: a module equal to `lcAst fs` up to locations is the located module. -/
theorem lcAstAt_of_sameUpToLoc (fs : List (String × LCFn)) {p : Module Loc}
    (h : SameUpToLoc p (lcAst fs)) :
    ∃ T0 T1 Ls, p = ktreesAstAt (mK (lcFns fs)) T0 T1 Ls ∧ Ls.length = fs.length ∧
      LCBodiesOk fs Ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerInv.lcAstAt_of_sameUpToLoc fs h

/-- **`MFnLowers` from its two halves**: elaboration (`hel`) and typed-body lowering from the
production entry state (`hcode`), flattening to `m.body` with the declared locals allocated. -/
theorem mFnLowers_of (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (m : MFn)
    (name : String) (L : KFnLocs) (hremap : ∀ n, C.info.remap n = n)
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr))
    (st : Lower.LState)
    (hel : Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int m.t)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int m.t))]
        [Convert.numType (.int m.t)] L.body L.field none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith C.lanes)).run
      ⟨store, { C.info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none
        [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int m.t)), L.p0⟩,
         ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int m.t)), L.p1⟩]) = .ok (cs, st))
    (hcs : cs.flatten = m.body) (hst : st.allocated.reverse = locLocals m.t m.nl) :
    MFnLowers C E i m name L :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerFunc.mFnLowers_of C E i m name L hremap typed
    store cs st hel hcode hcs hst

/-- **Production lowering of `lcAst fs`**, from the per-function success equations. -/
theorem lowerModule_lcAst_of (fs : List (String × LCFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hF : ∀ T0 T1 Ls, Ls.length = fs.length → LCBodiesOk fs Ls →
      ∀ y ∈ (lcFns fs).zipIdx.zip Ls, MFnLowers (kFieldCtxAt (mK (lcFns fs)) T0 T1 Ls)
        (kEnvAt (mK (lcFns fs)) T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2)
    (p : Module Loc) (hp : SameUpToLoc p (lcAst fs)) :
    Lower.lowerModule p = .ok (multiLowered (lcFns fs)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallLower.lowerModule_lcAst_of fs hnd hF p hp

/-- **Production lowering of `lcAst fs`** (`Task.lowerLC fs`, `CExprLCall`), from distinct
export names and the per-function body obligation `Task.lcFnBodies fs`. -/
theorem lowerModule_lcAst_of_task (fs : List (String × LCFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hT : Task.lcFnBodies fs) :
    ∀ p, SameUpToLoc p (lcAst fs) → Lower.lowerModule p = .ok (multiLowered (lcFns fs)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallLower.lowerModule_lcAst_of_task fs hnd hT

end Silmaril.Wasm.Wax.Full.Decompile.Param
