module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringRender

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

theorem rendersFormat_iff (quoted : Bool) (value : Lists.Value) (out : Except Error FormatPiece) :
    RendersFormat quoted value out ↔ renderFormat quoted value = out :=
  Proofs.Languages.Starlark.Functions.Builtins.rendersFormat_iff quoted value out

theorem formatPiece_size_eq_length (piece : FormatPiece) : piece.size = piece.contents.length :=
  Proofs.Languages.Starlark.Functions.Builtins.formatPiece_size_eq_length piece

theorem scalarRenderings_iff (value : Lists.Value) (text : String) :
    ScalarRenderings value text ↔ scalarRenderText value = some text :=
  Proofs.Languages.Starlark.Functions.Builtins.scalarRenderings_iff value text

theorem stringRenders_iff (kind : StringRender) (value : Lists.Value) (out : Except Error Lists.Value) :
    StringRenders kind value out ↔ stringRenderQuery kind value = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringRenders_iff kind value out

/-- Conversion leaves the full state reached by argument preparation intact. -/
theorem stringRenderAt_eq_of_renders {kind : StringRender} {value : Lists.Value} {out : Except Error Lists.Value}
    (state : State) (ran : StringRenders kind value out) :
    stringRenderAt kind value state = fromExcept out state := by
  rw [stringRenderAt, (stringRenders_iff ..).mp ran]

/-- Even a raw input yields ordinary UTF-8 text after repr escaping. -/
theorem repr_result_isText {value result : Lists.Value}
    (checked : stringRenderQuery .repr value = .ok result) : ∃ text, result = .string text :=
  Proofs.Languages.Starlark.Functions.Builtins.repr_result_isText checked

/-- A Starlark string undergoes no encoding or size check in str. -/
theorem str_string_identity {value : Lists.Value} {bytes : Array UInt8}
    (read : value.stringBytes? = some bytes) : stringRenderQuery .str value = .ok value := by
  simp [stringRenderQuery, read]

end Silmaril.Languages.Starlark.Functions.Builtins
