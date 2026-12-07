module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerSecond.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab.Defs

@[expose] public section

/-! # The `f32` constant template with explicit locations: driver context and lowered output

`constModuleAst .f32 (Convert.floatLit .f32 b)` is the decompiled `f32.const b` module.
`constF32AstAt b ls lc` is the same module with every location a parameter: the eleven slots of
`ConstLocs` (shared with the `i32` and `i64` templates), plus `lc`, the ascription node. The body
is `F32BodyElab.f32LitAt b ls.lo ls.lop ls.li lc`. All hints are empty.

The environment, types, type field, field-lowering context and lowered module are the `f32`
analogues of the `i64` template's (`LowerDriverI64`, `LowerI64Out`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The declared type `t_0 = fn() -> f32`. -/
def constF32Type : SubType := ⟨.func ⟨[], [.f32]⟩, none, true, none, none⟩

/-- The types `collectEnv` returns for the `f32` template. -/
def constF32EnvTypes : List (String × SubType) :=
  [("t_0", constF32Type), ("<string>", Lower.stringType)]

/-- The module environment `collectEnv` returns for the `f32` template. -/
def constF32Env : Elab.ModuleEnv where
  types := constF32EnvTypes
  recGroups := [["t_0"], ["<string>"]]
  functions := [("f_0", Lower.sigOf ⟨[], [.f32]⟩)]

/-- The lowered type field of `t_0`. -/
def constF32TypesField (remap : String → String) : Target.Text.ModuleField :=
  .types #[(some "t_0", ⟨.func (Lower.funcType remap ⟨[], [.f32]⟩), none, true, none, none⟩)]

/-- The `f32` constant template with the locations `ls` and the ascription at `lc`. -/
def constF32AstAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, constF32Type), ls.tyEntry⟩], ls.tyField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.f32]⟩)
      (none, [F32BodyElab.f32LitAt b ls.lo ls.lop ls.li lc])
      [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩]

/-- The field-lowering context of `constF32AstAt b ls lc`. -/
def constF32FieldCtxAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) : Lower.FieldCtx :=
  let m := constF32AstAt b ls lc
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constF32EnvTypes, env0 := constF32Env, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constF32Env.elems.map (·.1),
        describes := constF32EnvTypes.filterMap fun (n, st) =>
          st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constF32EnvTypes with remap := reuse.remap }, opts := {},
    module_ := m, selection := fun _ => none, reuse, scopeImports := constF32Env.globals, run := 0 }

/-- The `f32` template's field context at `Loc.dummy` everywhere. -/
def constF32FieldCtx (b : BitVec 32) : Lower.FieldCtx := constF32FieldCtxAt b .dummy Loc.dummy

/-- The lowered function field with constant text `s`. -/
def constF32FuncField (s : String) : Target.Text.ModuleField :=
  .func (some "f_0") (some (.id "t_0"), some { params := #[], results := #[.f32] }) []
    [.const (.f32 s)] ["run"] none

/-- The lowered `f32` template with constant text `s`. -/
def constF32Lowered (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.f32] },
            supertype := none, final := true, descriptor := none, describes := none })],
        constF32FuncField s ] }

/-- The decompiler's text of the `f32` constant with bits `b`. -/
def f32Text (b : BitVec 32) : String := signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower
