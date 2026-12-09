module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Defs

@[expose] public section

/-! # The lowering driver's context at the located shell

`BoundLowerCompose.Defs` gives the environment and field context production builds for
`boundModuleAst t ws`. This file gives them for the located shell `boundModuleAstAt t ls ws`
(`BoundModuleReloc`). The only difference is that the type field's parameter locations
`ls.tyP0`, `ls.tyP1` are kept in the declared type (`boundTypeT0At`). Everything below is a
description of what production computes, and is proved equal to it in `BoundLowerAt.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full


/-- The declared type `t_0 : (t, t) → t`, with its parameters at `ls.tyP0`, `ls.tyP1`. -/
def boundTypeT0At (t : Silmaril.Wasm.IntType) (ls : BoundLocs) : SubType :=
  ⟨.func ⟨[⟨(none, Convert.numType (.int t)), ls.tyP0⟩,
      ⟨(none, Convert.numType (.int t)), ls.tyP1⟩],
    [Convert.numType (.int t)]⟩, none, true, none, none⟩

/-- The types `collectEnv` returns for the located shell. -/
def boundEnvTypesAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs) : List (String × SubType) :=
  [("t_0", boundTypeT0At t ls), ("<string>", Lower.stringType)]

/-- The module environment `collectEnv` returns for the located shell. -/
def boundEnvAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs) : Elab.ModuleEnv where
  types := boundEnvTypesAt t ls
  recGroups := [["t_0"], ["<string>"]]
  functions := [("f_0", Lower.sigOf (treeSign t))]

/-- The field context production builds for the located shell, as in `boundFieldCtx`. -/
def boundFieldCtxAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs) (ws : List (Instr Loc)) :
    Lower.FieldCtx :=
  let m := boundModuleAstAt t ls ws
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := boundEnvTypesAt t ls, env0 := boundEnvAt t ls, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := (boundEnvAt t ls).elems.map (·.1),
        describes := (boundEnvTypesAt t ls).filterMap fun (n, st) =>
          st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo (boundEnvTypesAt t ls) with remap := reuse.remap }, opts := {},
    module_ := m,
    selection := fun _ => none, reuse, scopeImports := (boundEnvAt t ls).globals, run := 0 }

end Silmaril.Wasm.Wax.Full.Decompile.Param
