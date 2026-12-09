module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs

@[expose] public section

/-! # The two field passes of production lowering on the located constant-global module

`Lower.lowerModuleAll` runs `lowerFields` twice over `gConstAstAt b ls gl`. The first pass
(`globalsOnly`) registers the globals, and the second lowers every field, with each function body
seeing all globals. `Thms` gives both passes for any field context and starting environment.
The global's registration is derived, not assumed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The type field of `gConstLowered s` (#8938). -/
def gConstTypesField : Target.Text.ModuleField :=
  .types #[(some "t_0",
    { typ := .func { params := #[], results := #[.i32] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The field state after the type field and the global field of `gConstAstAt b ls gl`, from
`{ env := E }` in context `C`: `g_0` is registered as an immutable `i32` global, and the two
fields are emitted. -/
def gConstPrefixState (b : BitVec 32) (C : Lower.FieldCtx) (E : Elab.ModuleEnv) :
    Lower.FieldState :=
  { env := { E with globals := E.globals ++ [("g_0", false, .i32)] }
    out := [gConstTypesField,
      .global (some "g_0") ⟨false, .i32⟩ [.const (.i32 (Decompile.Literal.intSpelling b))] []]
    defined := [(("g_0", false, .i32), C.path)]
    prov := [.leaf C.run, .leaf C.run] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
