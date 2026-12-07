module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstGetElab

@[expose] public section

/-! # Production elaboration of the located constant-global function body: theorems

* `elabWith_get_global`: production `Elab.elabWith` on `get x`, when `x` is not a local and the
  environment binds it to a global of type `i32` (either mutability), allocates one fresh root
  `valtype i32` and returns `get x` on that cell, with the source location and hints kept.
* `elabFuncWith_get_global`: production `Elab.elabFuncWith cfg [] [.i32] [get x] lf none`, for
  any config, function location and environment binding `x` to an `i32` global, returns
  `[get x]` on cell `1` with store `constI32Store`. The final `checkValues` leaves the store
  unchanged, because cell `1` already holds `i32`.
* `elabFuncWith_gConstGetAt`: that, on the body of `gConstAstAt b ls gl`, at any location `gl`.
* `lowerLocatedRec_gConstAstAt_func_noOwner_of_global`: #8956's second-pass function step with its
  elaboration premise discharged. The only remaining premise about the environment is that the
  post-global environment binds `g_0` to an `i32` global.

The config, the field context and the first pass are not constrained here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem elabWith_get_global (cfg : Config) (x : Ident) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (m : Bool)
    (hl : st.locals.lookup x.desc = none) (hg : env.globals.lookup x.desc = some (m, .i32)) :
    ((elabWith cfg (.mk (.get x) loc hints)).run env).run st =
      .ok (.mk (.get x) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with
          nodes := st.store.nodes.push (Node.root (.valtype ⟨.i32, none⟩)) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab.elabWith_get_global cfg x loc hints env
    st m hl hg

theorem elabFuncWith_get_global (cfg : Config) (env : ModuleEnv) (lf : Loc) (x : Ident)
    (loc : Loc) (hints : Hints) (m : Bool) (hg : env.globals.lookup x.desc = some (m, .i32)) :
    Elab.run env (elabFuncWith cfg [] [.i32] [.mk (.get x) loc hints] lf none) =
      .ok ([.mk (.get x) ⟨#[1], loc⟩ hints], constI32Store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab.elabFuncWith_get_global cfg env lf x
    loc hints m hg

theorem elabFuncWith_gConstGetAt (cfg : Config) (env : ModuleEnv) (lf : Loc) (gl : GReadLocs)
    (m : Bool) (hg : env.globals.lookup "g_0" = some (m, .i32)) :
    Elab.run env (elabFuncWith cfg [] [.i32] [gConstGetAt gl] lf none) =
      .ok ([.mk (.get ⟨"g_0", gl.getId⟩) ⟨#[1], gl.getE⟩ {}], constI32Store) :=
  elabFuncWith_get_global cfg env lf ⟨"g_0", gl.getId⟩ gl.getE {} m hg

theorem lowerLocatedRec_gConstAstAt_func_noOwner_of_global (ls : ConstLocs) (gl : GReadLocs)
    (st : FieldState) (C : FieldCtx) (L : GC.LEnv) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hcf : C.opts.collectForms = false) (m : Bool)
    (hglob : (st.env.globals ++
        C.allGlobals.filter (fun (g, _, _) => !(st.env.globals.any (·.1 == g)))).lookup "g_0" =
      some (m, .i32)) :
    lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩ st C =
      .ok { st with
        out := st.out ++ [.func (some "f_0") (some (.id (C.info.remap "t_0")), some ⟨#[], #[.i32]⟩)
          [] [.globalGet (.id (C.info.remap "g_0"))] ["run"] none]
        prov := st.prov ++
          [.func C.run (stmtNodes (fun _ _ => none) ([gConstGetAt gl].flatMap Conditions.instrItems))] } :=
  lowerLocatedRec_gConstAstAt_func_noOwner ls gl st C L hL hown hg hcf constI32Store
    ⟨"g_0", gl.getId⟩ ⟨#[1], gl.getE⟩ {} (elabFuncWith_gConstGetAt C.cfg _ ls.fnField gl m hglob)
    rfl rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
