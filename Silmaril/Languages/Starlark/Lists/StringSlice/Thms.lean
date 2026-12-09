module

public import Silmaril.Languages.Starlark.Lists.StringSlice.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.StringSlice

public section

namespace Silmaril.Languages.Starlark.Lists.StringSlice

theorem bounds_iff (size : Nat) (start stop stride : Value) (out : Except Error RangeValue) :
    Bounds size start stop stride out ↔ normalizeStringSlice size start stop stride = out :=
  Proofs.Languages.Starlark.Lists.StringSlice.bounds_iff size start stop stride out

theorem selects_iff (source : List UInt8) (span : RangeValue) (fields : List UInt8) :
    Selects span (if span.step > 0 then source.zipIdx else source.zipIdx.reverse) fields ↔
      sliceFields source span = fields :=
  Proofs.Languages.Starlark.Lists.StringSlice.selects_iff source span fields

theorem slices_iff (state : State) (source : Array UInt8) (start stop stride : Value) (out : Outcome Value) :
    Slices state source start stop stride out ↔
      (fromExcept (readStringSlice source start stop stride) : Meaning Value) state = out :=
  Proofs.Languages.Starlark.Lists.StringSlice.slices_iff state source start stop stride out

/-- A successful slice exposes the exact selected bytes through the usual
string observation, regardless of their UTF-8 validity. -/
theorem slices_bytes {state source start stop stride result final}
    (ran : Slices state source start stop stride (.ok result final)) :
    final = state ∧ ∃ offsets bytes,
      Bounds source.size start stop stride (.ok offsets) ∧
      Selects offsets (if offsets.step > 0 then source.toList.zipIdx else source.toList.zipIdx.reverse) bytes ∧
      result.stringBytes? = some bytes.toArray :=
  Proofs.Languages.Starlark.Lists.StringSlice.slices_bytes ran

theorem readSlice_iff {state : State} {receiver : Value} {source : Array UInt8}
    (read : receiver.stringBytes? = some source) (start stop stride : Value) (out : Outcome Value) :
    Slices state source start stop stride out ↔ readSlice receiver start stop stride state = out := by
  cases receiver <;> simp [Value.stringBytes?] at read
  all_goals subst source; exact slices_iff ..

theorem concatenateStringBytes_exact (left right : Array UInt8) (state : State) :
    match concatenateStringBytes left right state with
    | .ok value final => final = state ∧ left.size + right.size ≤ sequenceSizeLimit ∧
        value.stringBytes? = some (left ++ right)
    | .error error final => final = state ∧ sequenceSizeLimit < left.size + right.size ∧
        error = .sequenceSizeLimit (left.size + right.size) :=
  Proofs.Languages.Starlark.Lists.StringSlice.concatenateStringBytes_exact left right state

end Silmaril.Languages.Starlark.Lists.StringSlice
