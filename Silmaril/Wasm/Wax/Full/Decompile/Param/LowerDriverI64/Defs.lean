module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerSecond.Defs

@[expose] public section

/-! # The `i64` constant template with explicit locations: driver context

`constModuleAst .i64 (Convert.intLit .i64 b)` is the decompiled `i64.const b` module. Its body is
the `i32`-shaped literal under the ascription `(… : i64)`. `constI64AstAt b ls lc` is the same
module with every location a parameter:
* the eleven slots of `ConstLocs`, shared with the `i32` template (#8817);
* `lc`, the ascription node.

All hints are empty.

The environment, the types, the type field and the field-lowering context are the `i64`
analogues of `constEnv`, `constEnvTypes`, `constTypesField` and `constFieldCtxAt`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `Convert.intLit .i64 b`'s inner literal with explicit locations (the `i32` shape at 64 bits). -/
def intLitAt64 (b : BitVec 64) (lo lop li : Loc) : Instr Loc :=
  if b.toInt < 0 then
    .mk (.unOp ⟨.neg, lop⟩ (.mk (.int (toString (-b.toInt).toNat)) li {})) lo {}
  else .mk (.int (toString b.toInt.toNat)) lo {}

/-- `Convert.intLit .i64 b` with explicit locations: `intLitAt64` under `(… : i64)` at `lc`. -/
def i64LitAt (b : BitVec 64) (lo lop li lc : Loc) : Instr Loc :=
  .mk (.cast (intLitAt64 b lo lop li) (.ascribed .i64)) lc {}

/-- The declared type `t_0 = fn() -> i64`. -/
def constI64Type : SubType := ⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩

/-- The types `collectEnv` returns for the `i64` template. -/
def constI64EnvTypes : List (String × SubType) :=
  [("t_0", constI64Type), ("<string>", Lower.stringType)]

/-- The module environment `collectEnv` returns for the `i64` template. -/
def constI64Env : Elab.ModuleEnv where
  types := constI64EnvTypes
  recGroups := [["t_0"], ["<string>"]]
  functions := [("f_0", Lower.sigOf ⟨[], [.i64]⟩)]

/-- The lowered type field of `t_0`. -/
def constI64TypesField (remap : String → String) : Target.Text.ModuleField :=
  .types #[(some "t_0", ⟨.func (Lower.funcType remap ⟨[], [.i64]⟩), none, true, none, none⟩)]

/-- The `i64` constant template with the locations `ls` and the ascription at `lc`. -/
def constI64AstAt (b : BitVec 64) (ls : ConstLocs) (lc : Loc) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, constI64Type), ls.tyEntry⟩], ls.tyField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩)
      (none, [i64LitAt b ls.lo ls.lop ls.li lc]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩]

/-- The field-lowering context of `constI64AstAt b ls lc`. -/
def constI64FieldCtxAt (b : BitVec 64) (ls : ConstLocs) (lc : Loc) : Lower.FieldCtx :=
  let m := constI64AstAt b ls lc
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constI64EnvTypes, env0 := constI64Env, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constI64Env.elems.map (·.1),
        describes := constI64EnvTypes.filterMap fun (n, st) =>
          st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constI64EnvTypes with remap := reuse.remap }, opts := {},
    module_ := m, selection := fun _ => none, reuse, scopeImports := constI64Env.globals, run := 0 }

/-- The `i64` template's field context at `Loc.dummy` everywhere. -/
def constI64FieldCtx (b : BitVec 64) : Lower.FieldCtx := constI64FieldCtxAt b .dummy Loc.dummy

end Silmaril.Wasm.Wax.Full.Decompile.Param
