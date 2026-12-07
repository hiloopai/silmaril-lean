module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs

/-! # Rendered text of named function-type declarations

The *text* side of `FuncTypeParse` (#9449), whose results are about token kinds. These are the
characters production `Render.field` prints for `typeDeclTarget tn ps R`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

/-- The rendered parameter list `T₁, …, Tₖ`. -/
def tyListText (ps : List SType) : String := ", ".intercalate (ps.map SType.name)

/-- The rendered declaration `type tn = fn(T₁, …, Tₖ) -> R;` and its newline. -/
def typeDeclText (tn : String) (ps : List SType) (R : SType) : String :=
  "type " ++ tn ++ " = fn(" ++ tyListText ps ++ ") -> " ++ R.name ++ ";\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
