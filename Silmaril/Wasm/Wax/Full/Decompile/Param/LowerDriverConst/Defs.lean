module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs

@[expose] public section

/-! # The constant template with explicit locations

`constAst b` carries `Loc.dummy` everywhere. The module that `parseString (constText b)` returns
is the same module with real source locations (`SameUpToLoc`). `constAstAt b ls` is the
template with every location a parameter: the eleven slots of `ConstLocs`. Every hint is empty,
as in the parsed module. `constAstAt b ConstLocs.dummy` is `constAst b`.

The body `intLitAt`, the typing `constTyping` and the elaboration fact `ConstElabWitnessAt` are
shared with the elaboration lane, in `ConstWitness/Defs.lean`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The locations of the constant template, in source order. -/
structure ConstLocs where
  /-- The `type` field. -/
  tyField : Loc
  /-- The type definition inside it. -/
  tyEntry : Loc
  /-- The name `t_0` there. -/
  tyId : Loc
  /-- The `fn` field. -/
  fnField : Loc
  /-- The name `f_0`. -/
  fnId : Loc
  /-- The type use `t_0` of `f_0`. -/
  fnTy : Loc
  /-- The value `"run"` of the `export` attribute. -/
  attrVal : Loc
  /-- The `export` attribute. -/
  attrSpan : Loc
  /-- The body's literal (the `-` node when negative). -/
  lo : Loc
  /-- The `-` operator (unused when non-negative). -/
  lop : Loc
  /-- The literal under `-` (unused when non-negative). -/
  li : Loc

/-- Every location `Loc.dummy`, as in `constAst b`. -/
def ConstLocs.dummy : ConstLocs :=
  ⟨Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy,
    Loc.dummy, Loc.dummy, Loc.dummy⟩

/-- The `export = "run"` attribute with explicit locations. -/
def exportRunAt (lv lspan : Loc) : Attribute :=
  { name := "export", value := some (.mk (.string none "run".toUTF8.toList) lv {}),
    guard := none, span := lspan }

/-- The constant template `constAst b` with the locations `ls`. -/
def constAstAt (b : BitVec 32) (ls : ConstLocs) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType)),
      ls.tyEntry⟩], ls.tyField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
      (none, [intLitAt b ls.lo ls.lop ls.li]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩]

/-- The field-lowering context of `constAstAt b ls`: `constFieldCtx b` with the located module. -/
def constFieldCtxAt (b : BitVec 32) (ls : ConstLocs) : Lower.FieldCtx :=
  let m := constAstAt b ls
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constEnvTypes, env0 := constEnv, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constEnv.elems.map (·.1),
        describes := constEnvTypes.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constEnvTypes with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse, scopeImports := constEnv.globals, run := 0 }

end Silmaril.Wasm.Wax.Full.Decompile.Param
