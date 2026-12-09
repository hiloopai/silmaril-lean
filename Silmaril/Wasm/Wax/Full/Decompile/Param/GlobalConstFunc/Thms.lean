module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.GetGlobal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstFunc

@[expose] public section

/-! # The production function step of the located constant-global module: theorems

* `lowerFuncWith_get`: production `Lower.lowerFuncWith` with the registered lanes
  `Lower.lanesWith L`, on a function `() -> i32` whose typed body is one `get x` with empty hints
  and whose only attribute is `export = "run"`. The body is `global.get` of `T.info.remap x.desc`
  (`GetGlobal.lowerAt_get_global`), with no allocated locals.
* `funcStep_gConstAstAt`: the second-pass `.func` step (`FuncOwner.funcStep`) on the function
  field of `gConstAstAt b ls gl`. It holds for independent locations `ls` and `gl`, any globals
  `G` the body is elaborated in, and any `ownerRun`.
* `lowerLocatedRec_gConstAstAt_func_noOwner`: production `lowerLocatedRec` on that field without
  owner scopes, the production default (`lowerModule` uses `{}` options). The body is elaborated
  in the post-global environment `st.env.globals` followed by the later `C.allGlobals`.
* `gConstLowered_func_field` (`rfl`): with `C.info.remap` fixing `t_0` and `g_0`, the emitted
  field is the function field of `gConstLowered s` (#8938).

**Remaining premises, all explicit:**
* the body's production elaboration (`hel`): `Elab.run` of `elabFuncWith C.cfg [] [.i32]
  [gConstGetAt gl] ls.fnField none` returns one typed `get x` with `x.desc = "g_0"` and empty
  hints;
* the field context's lanes are the registry `Lower.lanesWith L` (`hL`), as `lowerModuleAll`
  builds them;
* form collection is off (`hcf`), and this is the second pass (`hg`).

This does not show that elaboration succeeds, nor that `g_0` is a global (`lowerAt_get_global`
emits `global.get` for any non-local name that the lanes decline). The global field is
`GlobalConstFieldAt`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem lowerFuncWith_get (L : GC.LEnv) (T : Typing) (n ty : Ident) (lv lsp : Loc) (x : Ident)
    (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true) :
    lowerFuncWith (lanesWith L) T n (some ty) (some ⟨[], [.i32]⟩) [.mk (.get x) a h]
        [exportRunAt lv lsp] none =
      .ok (.func (some n.desc) (some (index T.info.remap ty), some (funcType T.info.remap ⟨[], [.i32]⟩))
        [] [.globalGet (.id (T.info.remap x.desc))] ["run"] none) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.lowerFuncWith_get L T n ty lv lsp x a h hh

theorem gConstAstAt_getElem_two (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) :
    (gConstAstAt b ls gl)[2]? = some ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩)
      (some ⟨[], [.i32]⟩) (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan],
      ls.fnField⟩ := rfl

theorem funcStep_gConstAstAt (ls : ConstLocs) (gl : GReadLocs) (f : Located (ModuleField Loc))
    (hf : f.loc = ls.fnField) (st : FieldState) (C : FieldCtx) (L : GC.LEnv)
    (hL : C.lanes = lanesWith L) (hcf : C.opts.collectForms = false)
    (G : List (String × Bool × ValType)) (r : Loc → Bool → Option Nat)
    (store : Elab.Store) (x : Ident) (a : Annot) (h : Hints)
    (hel : Elab.run { st.env with globals := G }
      (Elab.elabFuncWith C.cfg [] [.i32] [gConstGetAt gl] ls.fnField none) =
      .ok ([.mk (.get x) a h], store))
    (hx : x.desc = "g_0") (hh : Hints.isEmpty h = true) :
    FuncOwner.funcStep f ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩) none
        [gConstGetAt gl] [exportRunAt ls.attrVal ls.attrSpan] st C G r =
      .ok { st with
        out := st.out ++ [.func (some "f_0") (some (.id (C.info.remap "t_0")), some ⟨#[], #[.i32]⟩)
          [] [.globalGet (.id (C.info.remap "g_0"))] ["run"] none]
        prov := st.prov ++
          [.func C.run (stmtNodes r ([gConstGetAt gl].flatMap Conditions.instrItems))] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.funcStep_gConstAstAt ls gl f hf st C L hL
    hcf G r store x a h hel hx hh

theorem lowerLocatedRec_gConstAstAt_func_noOwner (ls : ConstLocs) (gl : GReadLocs)
    (st : FieldState) (C : FieldCtx) (L : GC.LEnv) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hcf : C.opts.collectForms = false)
    (store : Elab.Store) (x : Ident) (a : Annot) (h : Hints)
    (hel : Elab.run { st.env with globals := (st.env.globals ++
        C.allGlobals.filter (fun (g, _, _) => !(st.env.globals.any (·.1 == g)))) }
      (Elab.elabFuncWith C.cfg [] [.i32] [gConstGetAt gl] ls.fnField none) =
      .ok ([.mk (.get x) a h], store))
    (hx : x.desc = "g_0") (hh : Hints.isEmpty h = true) :
    lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩ st C =
      .ok { st with
        out := st.out ++ [.func (some "f_0") (some (.id (C.info.remap "t_0")), some ⟨#[], #[.i32]⟩)
          [] [.globalGet (.id (C.info.remap "g_0"))] ["run"] none]
        prov := st.prov ++
          [.func C.run (stmtNodes (fun _ _ => none) ([gConstGetAt gl].flatMap Conditions.instrItems))] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.lowerLocatedRec_gConstAstAt_func_noOwner
    ls gl st C L hL hown hg hcf store x a h hel hx hh

/-- With `remap` fixing `t_0` and `g_0`, the emitted field is the function field of the lowered
target `gConstLowered s` (#8938). -/
theorem gConstLowered_func_field (s : String) (remap : String → String)
    (ht : remap "t_0" = "t_0") (hg : remap "g_0" = "g_0") :
    (gConstLowered s).fields[2]? = some (.func (some "f_0") (some (.id (remap "t_0")),
      some ⟨#[], #[.i32]⟩) [] [.globalGet (.id (remap "g_0"))] ["run"] none) := by
  rw [ht, hg]; rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
