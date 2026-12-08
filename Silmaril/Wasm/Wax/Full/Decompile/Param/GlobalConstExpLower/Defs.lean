module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.Defs

@[expose] public section

/-! # Production lowering of the located exported constant-global module: definitions

The field context and field states of `Lower.lowerModuleAll (gConstExpAstAt b n ls gl el) {}`.
They are those of the unexported module (`GlobalConstModule`, `GlobalConstPasses`,
`GlobalConstFieldPasses`) with the global's lowered field carrying the inline export `n`:
* `gConstExpGlobalField n s`: the global field `global $g_0 (export "n") i32 (i32.const s)`;
* `gConstExpPrefixState`, `gConstExpFieldsState`: the states after the type and global fields,
  and after all three fields;
* `gConstExpFieldCtxAt`: the context `lowerModuleAll` builds;
* `gConstExpOut n s`: the second pass's output with the identity remap. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered global field, exported as `n`, with literal text `s`. -/
def gConstExpGlobalField (n s : String) : Target.Text.ModuleField :=
  .global (some "g_0") ⟨false, .i32⟩ [.const (.i32 s)] [n]

/-- The field state after the type field and the exported global field, from `{ env := E }`. -/
def gConstExpPrefixState (b : BitVec 32) (n : String) (C : Lower.FieldCtx) (E : Elab.ModuleEnv) :
    Lower.FieldState :=
  { env := { E with globals := E.globals ++ [("g_0", false, .i32)] }
    out := [gConstTypesField, gConstExpGlobalField n (Decompile.Literal.intSpelling b)]
    defined := [(("g_0", false, .i32), C.path)]
    prov := [.leaf C.run, .leaf C.run] }

/-- The field state after both passes. -/
def gConstExpFieldsState (b : BitVec 32) (n : String) (gl : GReadLocs) (C : Lower.FieldCtx)
    (E : Elab.ModuleEnv) : Lower.FieldState :=
  { gConstExpPrefixState b n C E with
    out := (gConstExpPrefixState b n C E).out ++ [gConstFuncField C.info.remap]
    prov := (gConstExpPrefixState b n C E).prov ++
      [.func C.run (Lower.stmtNodes (fun _ _ => none) ([gConstGetAt gl].flatMap Conditions.instrItems))] }

/-- The field context of `lowerModuleAll (gConstExpAstAt b n ls gl el) {}`. -/
def gConstExpFieldCtxAt (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs)
    (el : ExpLocs) : Lower.FieldCtx :=
  let m := gConstExpAstAt b n ls gl el
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constEnvTypes, env0 := constEnv, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constEnv.elems.map (·.1),
        describes := constEnvTypes.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constEnvTypes with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse, scopeImports := constEnv.globals, run := 0 }

/-- The second pass's output fields, with the identity remap. -/
def gConstExpOut (n s : String) : List Target.Text.ModuleField :=
  [gConstTypesField, gConstExpGlobalField n s, gConstFuncField id]

end Silmaril.Wasm.Wax.Full.Decompile.Param
