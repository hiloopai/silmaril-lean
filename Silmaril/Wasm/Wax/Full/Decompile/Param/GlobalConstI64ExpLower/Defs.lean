module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Defs

@[expose] public section

/-! # Production lowering of the located exported `i64` constant-global module: definitions

The field context and field states of `Lower.lowerModuleAll (gConstI64ExpAstAt b n ls gl el) {}`.
They are those of the unexported `i64` module (`GlobalConstI64`) with the global's lowered field
carrying the inline export `n`, as in the `i32` lane (`GlobalConstExpLower`):
* `gConstI64ExpGlobalField n s`: the global field `global $g_0 (export "n") i64 (i64.const s)`;
* `gConstI64ExpPrefixState`, `gConstI64ExpFieldsState`: the states after the type and global
  fields, and after all three fields;
* `gConstI64ExpFieldCtxAt`: the context `lowerModuleAll` builds;
* `gConstI64ExpOut n s`: the second pass's output with the identity remap. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered global field, exported as `n`, with literal text `s`. -/
def gConstI64ExpGlobalField (n s : String) : Target.Text.ModuleField :=
  .global (some "g_0") ⟨false, .i64⟩ [.const (.i64 s)] [n]

/-- The field state after the type field and the exported global field, from `{ env := E }`. -/
def gConstI64ExpPrefixState (b : BitVec 64) (n : String) (C : Lower.FieldCtx)
    (E : Elab.ModuleEnv) : Lower.FieldState :=
  { env := { E with globals := E.globals ++ [("g_0", false, .i64)] }
    out := [gConstI64TypesField, gConstI64ExpGlobalField n (Decompile.Literal.intSpelling b)]
    defined := [(("g_0", false, .i64), C.path)]
    prov := [.leaf C.run, .leaf C.run] }

/-- The field state after both passes. -/
def gConstI64ExpFieldsState (b : BitVec 64) (n : String) (gl : GReadLocs) (C : Lower.FieldCtx)
    (E : Elab.ModuleEnv) : Lower.FieldState :=
  { gConstI64ExpPrefixState b n C E with
    out := (gConstI64ExpPrefixState b n C E).out ++ [gConstI64FuncField C.info.remap]
    prov := (gConstI64ExpPrefixState b n C E).prov ++
      [.func C.run (Lower.stmtNodes (fun _ _ => none)
        ([gConstGetAt gl].flatMap Conditions.instrItems))] }

/-- The field context of `lowerModuleAll (gConstI64ExpAstAt b n ls gl el) {}`. -/
def gConstI64ExpFieldCtxAt (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs)
    (el : ExpLocs) : Lower.FieldCtx :=
  let m := gConstI64ExpAstAt b n ls gl el
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constI64EnvTypes, env0 := constI64Env, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constI64Env.elems.map (·.1),
        describes := constI64EnvTypes.filterMap fun (n, st) =>
          st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constI64EnvTypes with remap := reuse.remap }, opts := {},
    module_ := m, selection := fun _ => none, reuse, scopeImports := constI64Env.globals,
    run := 0 }

/-- The second pass's output fields, with the identity remap. -/
def gConstI64ExpOut (n s : String) : List Target.Text.ModuleField :=
  [gConstI64TypesField, gConstI64ExpGlobalField n s, gConstI64FuncField id]

end Silmaril.Wasm.Wax.Full.Decompile.Param
