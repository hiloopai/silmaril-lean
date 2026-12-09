module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Thms
import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Binary64 (generalFloatText_iff)

private theorem render_string {quoted value bytes} (read : Value.stringBytes? value = some bytes) :
    renderFormat quoted value = .ok (if quoted then .quoted bytes else .bytes bytes) := by
  cases value <;> cases read <;> cases quoted <;> rfl

theorem renderFormat_eq {quoted value out} (ran : RendersFormat quoted value out) :
    renderFormat quoted value = out := by
  cases ran with
  | plain bytes mode => simp [render_string bytes, mode]
  | quote bytes mode => simp [render_string bytes, mode]
  | float spelling => simp [renderFormat, scalarRenderText, (generalFloatText_iff ..).mp spelling]
  | excluded bytes notNone notBool notInt notFloat =>
    cases value with
    | scalar scalar =>
      cases scalar with
      | none => exact (notNone rfl).elim
      | bool => exact (notBool _ rfl).elim
      | int => exact (notInt _ rfl).elim
      | float => exact (notFloat _ rfl).elim
    | string | rawString => cases bytes
    | _ => rfl
  | _ => rfl

private theorem rendersString {value : Value} {bytes : Array UInt8} (quoted : Bool)
    (read : value.stringBytes? = some bytes) : RendersFormat quoted value (renderFormat quoted value) := by
  cases quoted
  · exact renderFormat_eq (.plain read rfl) ▸ RendersFormat.plain read rfl
  · exact renderFormat_eq (.quote read rfl) ▸ RendersFormat.quote read rfl

theorem rendersFormat_run (quoted : Bool) (value : Value) :
    RendersFormat quoted value (renderFormat quoted value) := by
  cases value with
  | scalar scalar =>
    cases scalar with
    | none => exact .none
    | bool flag => exact .boolean flag
    | int number => exact .integer number
    | float => exact .float ((generalFloatText_iff ..).mpr rfl)
  | string | rawString => exact rendersString quoted rfl
  | _ => exact .excluded rfl (by simp) (by simp) (by simp) (by simp)

theorem rendersFormat_iff (quoted : Bool) (value : Value) (out : Except Error FormatPiece) :
    RendersFormat quoted value out ↔ renderFormat quoted value = out :=
  ⟨renderFormat_eq, fun computed => computed ▸ rendersFormat_run quoted value⟩

theorem formatPiece_size_eq_length (piece : FormatPiece) : piece.size = piece.contents.length := by
  cases piece with
  | byte => rfl
  | bytes => simp [FormatPiece.size, FormatPiece.contents]
  | quoted => exact quoteStringSize_eq_length _

private theorem scalar_eq {value : Value} {text : String} (ran : ScalarRenderings value text) :
    scalarRenderText value = some text := by
  cases ran with
  | float spelling => simp [scalarRenderText, (generalFloatText_iff ..).mp spelling]
  | _ => rfl

private theorem scalar_bytes {value : Value} {text : String} (ran : ScalarRenderings value text) :
    value.stringBytes? = none := by
  cases ran <;> rfl

private theorem scalar_of_eq {value : Value} {text : String} (read : scalarRenderText value = some text) :
    ScalarRenderings value text := by
  cases value with
  | scalar scalar =>
    cases scalar with
    | none => cases read; exact .none
    | bool flag => cases read; exact .boolean flag
    | int number => cases read; exact .integer number
    | float => exact .float ((generalFloatText_iff ..).mpr (Option.some.inj read))
  | _ => cases read

theorem scalarRenderings_iff (value : Value) (text : String) :
    ScalarRenderings value text ↔ scalarRenderText value = some text :=
  ⟨scalar_eq, scalar_of_eq⟩

private theorem render_eq {kind : StringRender} {value : Value} {out : Except Error Value}
    (ran : StringRenders kind value out) : stringRenderQuery kind value = out := by
  cases ran with
  | plain read => simp [stringRenderQuery, read]
  | quoted read rendered =>
    simp [stringRenderQuery, read, (quotesString_iff ..).mp rendered]
  | scalar rendered fits =>
    simp [stringRenderQuery, scalar_bytes rendered, scalar_eq rendered, checkSequenceSize, fits,
      bind, Except.bind, pure, Except.pure]
  | oversizedScalar rendered tooLarge =>
    simp [stringRenderQuery, scalar_bytes rendered, scalar_eq rendered, checkSequenceSize,
      Nat.not_le.mpr tooLarge, bind, Except.bind]
  | excluded noString noScalar =>
    cases read : scalarRenderText value with
    | none => simp [stringRenderQuery, noString, read]
    | some text => exact (noScalar text (scalar_of_eq read)).elim

private theorem render_total (kind : StringRender) (value : Value) : ∃ out, StringRenders kind value out := by
  cases bytes : value.stringBytes? with
  | some input =>
    cases kind with
    | str => exact ⟨_, .plain bytes⟩
    | repr => exact ⟨_, .quoted bytes ((quotesString_iff ..).mpr rfl)⟩
  | none =>
    cases read : scalarRenderText value with
    | none => exact ⟨_, .excluded bytes (fun _ ran => Option.some_ne_none _ ((scalar_eq ran).symm.trans read))⟩
    | some text =>
      have spelling := scalar_of_eq read
      by_cases fits : text.utf8ByteSize ≤ sequenceSizeLimit
      · exact ⟨_, .scalar spelling fits⟩
      · exact ⟨_, .oversizedScalar spelling (Nat.lt_of_not_ge fits)⟩

theorem stringRenders_iff (kind : StringRender) (value : Value) (out : Except Error Value) :
    StringRenders kind value out ↔ stringRenderQuery kind value = out := by
  constructor
  · exact render_eq
  · intro computed
    obtain ⟨_, ran⟩ := render_total kind value
    exact ((render_eq ran).symm.trans computed) ▸ ran

theorem repr_result_isText {value result : Value}
    (checked : stringRenderQuery .repr value = .ok result) : ∃ text, result = .string text := by
  cases source : value.stringBytes? with
  | some bytes =>
    cases rendered : quoteString ⟨bytes⟩ with
    | error => simp [stringRenderQuery, source, rendered, Except.map] at checked
    | ok output =>
      have valid := quoteString_validUTF8 rendered
      simp only [stringRenderQuery, source, rendered, Except.map, Value.ofStringBytes,
        dite_eq_left valid, Except.ok.injEq] at checked
      exact ⟨_, checked.symm⟩
  | none =>
    cases scalar : scalarRenderText value with
    | none => simp [stringRenderQuery, source, scalar] at checked
    | some text =>
      by_cases fits : text.utf8ByteSize ≤ sequenceSizeLimit
      · simp [stringRenderQuery, source, scalar, checkSequenceSize, fits, bind, Except.bind,
          pure, Except.pure] at checked
        exact ⟨text, checked.symm⟩
      · simp [stringRenderQuery, source, scalar, checkSequenceSize, fits, bind, Except.bind] at checked

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
