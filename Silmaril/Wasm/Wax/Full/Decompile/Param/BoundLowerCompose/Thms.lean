module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerCompose

@[expose] public section

/-! # The conditional lowering driver on the two-parameter `run` module, and its Pw instance

`lowerModule_boundModuleAst_of` reduces production `Lower.lowerModule (boundModuleAst t ws)`, for
every body `ws`, to two premises: the elaboration witness `hel` and the typed-body lowering result
`hcode`. These are stated with production's exact environment, configuration, lanes and
`TypeInfo`. Three explicit post-pass conditions on the lowered code (`hrefs`, `hls`, `hfun`) are
also needed:
* `hrefs` alone does not cover `synthesizedFields`' `ref.func` collection, so `hfun` is separate;
* `hls` covers the locals' value types.

`lowerModule_pw_of` instantiates it on the parameter-write subprofile, with the explicit lowered
target `pwLowered`.

**Boundary.**
* `hel` and `hcode` are premises: there is no claim that elaboration or body lowering succeeds
  (no body totality).
* The conclusions concern `lowerModule` on the AST itself. There is no `SameUpToLoc` relocation
  and no `lowerModuleAll` provenance.
* `hel` and `hcode` are production `FuncOwner.funcStep`'s own elaboration and body-lowering
  runs on `boundField t ws`, with no conversion. The context, configuration, lanes, `TypeInfo`
  (with `sideRemap` cleared), location and initial `Fragment.lowerEntry` state agree
  definitionally. The signature is production `funcSigOf`'s result (`funcSigOf_bound`). Neither
  premise is discharged here. The final code `cs` and state `st`, including the allocated locals,
  stay arbitrary. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Lower

/-- **The driver's environment**: production `collectEnv` on `boundModuleAst t ws`, for every
body. -/
theorem collectEnv_boundExact (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    Lower.collectEnv (boundModuleAst t ws) = .ok (boundEnvTypes t, boundEnv t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP.collectEnv_boundExact t ws

/-- The driver's lanes are the registered lanes over `boundL t` (definitionally). -/
theorem lanes_bound (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    (boundFieldCtx t ws).lanes = Lower.lanesWith (boundL t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP.lanes_bound t ws

/-- The driver's `remap` keeps `t_0`; it rewrites only `<func:…>` names. -/
theorem remap_t0 (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    (boundFieldCtx t ws).info.remap "t_0" = "t_0" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP.remap_t0 t ws

/-- **Layer A**: production `lowerFuncWith` on the `run` signature, from the typed-body map
result, run from the real initial state `Fragment.lowerEntry none (treeSign t).params`. The body,
its code and the final allocation state are arbitrary. -/
theorem lowerFuncWith_of_bodyCode (L : GC.LEnv) (t : Silmaril.Wasm.IntType)
    (typed : List TypedInstr) (store : Elab.Store) (info : TypeInfo)
    (cs : List (List Target.TInstr)) (st : LState)
    (hex : Lower.exports (Convert.ident (Convert.funcName 0)).desc
      [Convert.stringAttr "export" "run"] = .ok ["run"])
    (hpri : Lower.compilationPriority [Convert.stringAttr "export" "run"] = none)
    (hcode : ((typed.mapM (Lower.lowerWith (Lower.lanesWith L))).run ⟨store, info⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st)) :
    Lower.lowerFuncWith (Lower.lanesWith L) ⟨store, info⟩
      (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
      (some (treeSign t)) typed [Convert.stringAttr "export" "run"] none =
      .ok (.func (some (Convert.ident (Convert.funcName 0)).desc)
        (some (Lower.index info.remap (Convert.ident (Convert.typeName 0))),
          some (Lower.funcType info.remap (treeSign t)))
        st.allocated.reverse cs.flatten ["run"] none) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP.lowerFuncWith_of_bodyCode
    L t typed store info cs st hex hpri hcode

/-- **The conditional driver.** For every body `ws`, production `Lower.lowerModule` on
`boundModuleAst t ws` returns the type field and the lowered function field, given:
* `hel`: the elaboration witness, in the driver's exact environment and configuration;
* `hcode`: the typed-body lowering result, over the driver's actual lanes and `TypeInfo`
  (`sideRemap` cleared, as production `funcStep` passes it), from `Fragment.lowerEntry`;
* `hrefs`, `hls`, `hfun`: the post-pass conditions on the actual lowered code and locals.

`hel` and `hcode` are premises: nothing here claims that elaboration or body lowering succeeds.
The conclusion concerns the `lowerModule` projection on this AST only. It makes no relocation
claim and says nothing about provenance. -/
theorem lowerModule_boundModuleAst_of (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr)) (st : LState)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t ws).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results ws Loc.dummy none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith (boundFieldCtx t ws).lanes)).run
      ⟨store, { (boundFieldCtx t ws).info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st))
    (hrefs : ∀ i ∈ Target.preorderList cs.flatten, Lower.typeRefs i = [])
    (hls : ∀ l ∈ st.allocated.reverse, Lower.valRef l.2 = [])
    (hfun : Lower.refFuncs (Target.preorderList cs.flatten) = []) :
    Lower.lowerModule (boundModuleAst t ws) =
      .ok { name := none, fields := [boundTypesField t (boundFieldCtx t ws).info.remap,
        boundFuncOut t (boundFieldCtx t ws).info.remap st.allocated.reverse cs.flatten] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP.lowerModule_boundModuleAst_of
    t ws typed store cs st hel hcode hrefs hls hfun

/-- **Pw instance.** On the parameter-write subprofile, given `hel` and `hcode` (premises, not
solved) and the postconditions `hc` (the code is `pwTcode`) and `hst` (no allocated locals),
production `Lower.lowerModule` on the decompiled AST returns the explicit target `pwLowered`. The
post-pass conditions follow from `pwTcode`'s shape. This is `Task.lowerPw`'s conclusion at the AST
itself: there is no relocation quantifier. -/
theorem lowerModule_pw_of (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr)) (st : LState)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t ((pwStmts ws e).map fun s => (s.toB).wax t)).cfg
        ((treeSign t).params.map (·.desc)) (treeSign t).results
        ((pwStmts ws e).map fun s => (s.toB).wax t) Loc.dummy none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith
        (boundFieldCtx t ((pwStmts ws e).map fun s => (s.toB).wax t)).lanes)).run
      ⟨store, { (boundFieldCtx t ((pwStmts ws e).map fun s => (s.toB).wax t)).info with
        sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st))
    (hc : cs.flatten = pwTcode t ws e) (hst : st.allocated = []) :
    Lower.lowerModule (xtreesAstL [("run", pwFn t ws e)]) = .ok (pwLowered t ws e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP.lowerModule_pw_of
    t ws e typed store cs st hel hcode hc hst

end Silmaril.Wasm.Wax.Full.Decompile.Param
