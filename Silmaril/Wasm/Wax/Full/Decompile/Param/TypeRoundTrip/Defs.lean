module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs

/-! # The `type t_0 = fn() -> i32;` field as a round-trip field

The type declaration the decompiler emits for constant `i32` functions (`manyConstAst`'s first
field): its rendered text and its parser segment.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- The type field `type t_0 = fn() -> i32;`, at `Loc.dummy`. -/
def typeI32Target : Located (ModuleField Loc) :=
  Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
    (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))])

/-- Its rendered text. -/
def typeI32Text : String := "type t_0 = fn() -> i32;\n"

/-- Its field segment (`ManyParse.typeKinds`, fuel offset `1`). -/
def typeI32Seg : FieldSeg := ⟨typeKinds, 1, typeI32Target⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip
