module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.Defs

@[expose] public section

/-! # The assembled field passes of the located constant-global module

`gConstFieldsState b gl C E` is the field state after the second pass over `gConstAstAt b ls gl`
from `{ env := E }` in context `C`. It is `gConstPrefixState b C E` (#8970) followed by the
lowered function field and its provenance piece. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered function field, with the context's type-name remap. -/
def gConstFuncField (remap : String → String) : Target.Text.ModuleField :=
  .func (some "f_0") (some (.id (remap "t_0")), some ⟨#[], #[.i32]⟩) []
    [.globalGet (.id (remap "g_0"))] ["run"] none

/-- The field state after both passes. -/
def gConstFieldsState (b : BitVec 32) (gl : GReadLocs) (C : Lower.FieldCtx)
    (E : Elab.ModuleEnv) : Lower.FieldState :=
  { gConstPrefixState b C E with
    out := (gConstPrefixState b C E).out ++ [gConstFuncField C.info.remap]
    prov := (gConstPrefixState b C E).prov ++
      [.func C.run (Lower.stmtNodes (fun _ _ => none) ([gConstGetAt gl].flatMap Conditions.instrItems))] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
