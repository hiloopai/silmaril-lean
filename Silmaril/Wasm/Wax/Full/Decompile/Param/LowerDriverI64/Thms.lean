module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerDriverI64

/-! # The lowering driver on the `i64` constant template, up to the elaboration call

These are production driver equations on the located `i64` template `constI64AstAt b ls lc`. They
hold at any locations, for every `b : BitVec 64`, and need no premise.

* `constI64AstAt_dummy`: at `Loc.dummy` everywhere, the template is the decompiled
  `constModuleAst .i64 (Convert.intLit .i64 b)`.
* `ctxI64_cfg`: the elaboration config is `Elab.configWith [("f_0", "t_0", false)] false` at
  every location.
* `lowerModuleAll_constI64AstAt_elab`: `Lower.lowerModuleAll (constI64AstAt b ls lc) {}` is
  exactly this continuation:
  1. the elaboration call `Elab.run constI64Env (Elab.elabFuncWith cfg [] [.i64] [i64LitAt …] ls.fnField none)`;
  2. `Lower.lowerFuncWith` on its typed body and store;
  3. the post-pass `postPassOf` on the type field and the function field.

  Every stage before elaboration is evaluated: checks, environment, features, both field passes.
  Nothing after it is: the elaboration result and the function lowering stay symbolic.

This fixes the exact inputs of the `i64` elaboration witness: the environment `constI64Env`, the
config above, the body `i64LitAt b lo lop li lc` and the function location. The witness itself is
the elaboration lane's. The function step uses the typed-literal lowering of #8918. The resolve
stage and the pipeline are not claimed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem constI64AstAt_dummy (b : BitVec 64) :
    constI64AstAt b .dummy Loc.dummy = constModuleAst .i64 (Decompile.Convert.intLit .i64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.constI64AstAt_dummy b

theorem ctxI64_cfg (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    (constI64FieldCtxAt b ls lc).cfg = Elab.configWith [("f_0", "t_0", false)] false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.ctxI64_cfg b ls lc

theorem lowerModuleAll_constI64AstAt_elab (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModuleAll (constI64AstAt b ls lc) {} = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constI64Env
        (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.i64]
          [i64LitAt b ls.lo ls.lop ls.li lc] ls.fnField none))
      let field ← Lower.lowerFuncWith (constI64FieldCtx b).lanes
        ⟨store, { remap := (constI64FieldCtx b).info.remap,
                  structFields := (constI64FieldCtx b).info.structFields }⟩
        ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩) typed
        [exportRunAt ls.attrVal ls.attrSpan] none
      postPassOf (constI64FieldCtx b).info.remap
        { env := constI64Env, out := [constI64TypesField (constI64FieldCtx b).info.remap, field],
          prov := [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])],
          provComplete := !([field].any isModuleIf) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.lowerModuleAll_constI64AstAt_elab b ls lc

end Silmaril.Wasm.Wax.Full.Decompile.Param
