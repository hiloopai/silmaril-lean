module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundShellReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs

@[expose] public section

/-! # The lowering driver's context for the two-parameter `run` module

The data production `Lower.lowerModuleAll` computes for `boundModuleAst t ws`, for every body `ws`:
* `boundEnvTypes t` and `boundEnv t`: the declared type `t_0 : (t, t) → t`, the synthesized
  `<string>` type and the function `f_0`. These are what `collectEnv` returns
  (`collectEnv_boundExact`);
* `boundFieldCtx t ws`: the field context `C` the driver builds;
* `boundL t`: its lowering environment, whose lanes are `C.lanes` (`lanes_bound`);
* `boundTypesField t remap` and `boundFuncOut t remap ls code`: the type field and the
  lowered function field of the result.

The function field of the module is `boundField t ws` (`BoundShellReloc.Defs`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- The declared type `t_0 : (t, t) → t`, final. -/
def boundTypeT0 (t : Silmaril.Wasm.IntType) : SubType :=
  ⟨.func ⟨[Convert.L (none, Convert.numType (.int t)),
      Convert.L (none, Convert.numType (.int t))],
    [Convert.numType (.int t)]⟩, none, true, none, none⟩

/-- The types `collectEnv` returns for `boundModuleAst t ws`. -/
def boundEnvTypes (t : Silmaril.Wasm.IntType) : List (String × SubType) :=
  [("t_0", boundTypeT0 t), ("<string>", Lower.stringType)]

/-- The module environment `collectEnv` returns for `boundModuleAst t ws`. -/
def boundEnv (t : Silmaril.Wasm.IntType) : Elab.ModuleEnv where
  types := boundEnvTypes t
  recGroups := [["t_0"], ["<string>"]]
  functions := [("f_0", Lower.sigOf (treeSign t))]

/-- The lowering environment of the driver's lanes. -/
def boundL (t : Silmaril.Wasm.IntType) : Lower.GC.LEnv :=
  { elems := (boundEnv t).elems.map (·.1),
    describes := (boundEnvTypes t).filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) }

/-- The field context production `lowerModuleAll` builds for `boundModuleAst t ws` without
owner scopes, as in `Lower.lowerModuleAll` with default options. -/
def boundFieldCtx (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) : Lower.FieldCtx :=
  let m := boundModuleAst t ws
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := boundEnvTypes t, env0 := boundEnv t, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := (boundEnv t).elems.map (·.1),
        describes := (boundEnvTypes t).filterMap fun (n, st) =>
          st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo (boundEnvTypes t) with remap := reuse.remap }, opts := {},
    module_ := m,
    selection := fun _ => none, reuse, scopeImports := (boundEnv t).globals, run := 0 }

/-- The lowered type field of the result. -/
def boundTypesField (t : Silmaril.Wasm.IntType) (remap : String → String) :
    Target.Text.ModuleField :=
  match Lower.recType remap [Convert.L (Convert.ident "t_0", boundTypeT0 t)] with
  | .ok rt => .types rt
  | .error _ => .types #[]

/-- The lowered function field `lowerFuncWith` produces for the `run` signature, with locals `ls`
and code `code`. -/
def boundFuncOut (t : Silmaril.Wasm.IntType) (remap : String → String)
    (ls : List (Option String × Target.TValType)) (code : List Target.TInstr) :
    Target.Text.ModuleField :=
  .func (some (Convert.ident (Convert.funcName 0)).desc)
    (some (Lower.index remap (Convert.ident (Convert.typeName 0))),
      some (Lower.funcType remap (treeSign t)))
    ls code ["run"] none

end Silmaril.Wasm.Wax.Full.Decompile.Param
