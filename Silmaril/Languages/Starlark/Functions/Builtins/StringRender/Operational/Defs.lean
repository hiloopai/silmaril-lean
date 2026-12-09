module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Operational.Defs
public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

inductive RendersFormat (quoted : Bool) : Lists.Value → Except Error FormatPiece → Prop where
  | none : RendersFormat quoted (.scalar .none) (.ok (.bytes "None".toUTF8.data))
  | boolean (flag : Bool) :
      RendersFormat quoted (.scalar (.bool flag)) (.ok (.bytes (if flag then "True" else "False").toUTF8.data))
  | integer (number : Int) :
      RendersFormat quoted (.scalar (.int number)) (.ok (.bytes (toString number).toUTF8.data))
  | float {bits : UInt64} {text : String} : Binary64.GeneralFloatText bits false text →
      RendersFormat quoted (.scalar (.float bits)) (.ok (.bytes text.toUTF8.data))
  | plain {value bytes} :
      value.stringBytes? = some bytes → quoted = false → RendersFormat quoted value (.ok (.bytes bytes))
  | quote {value bytes} :
      value.stringBytes? = some bytes → quoted = true → RendersFormat quoted value (.ok (.quoted bytes))
  | excluded {value : Lists.Value} :
      value.stringBytes? = none → value ≠ .scalar .none →
      (∀ flag, value ≠ .scalar (.bool flag)) → (∀ number, value ≠ .scalar (.int number)) →
      (∀ bits, value ≠ .scalar (.float bits)) → RendersFormat quoted value (.error (.formatValue value quoted))

inductive ScalarRenderings : Lists.Value → String → Prop where
  | none : ScalarRenderings (.scalar .none) "None"
  | boolean (flag : Bool) : ScalarRenderings (.scalar (.bool flag)) (if flag then "True" else "False")
  | integer (number : Int) : ScalarRenderings (.scalar (.int number)) (toString number)
  | float {bits : UInt64} {text : String} : Binary64.GeneralFloatText bits false text →
      ScalarRenderings (.scalar (.float bits)) text

inductive StringRenders : StringRender → Lists.Value → Except Error Lists.Value → Prop where
  | plain {value : Lists.Value} {bytes : Array UInt8} :
      value.stringBytes? = some bytes → StringRenders .str value (.ok value)
  | quoted {value : Lists.Value} {bytes : Array UInt8} {out : Except Error (Array UInt8)} :
      value.stringBytes? = some bytes → QuotesString ⟨bytes⟩ out →
      StringRenders .repr value (out.map Lists.Value.ofStringBytes)
  | scalar {kind : StringRender} {value : Lists.Value} {text : String} :
      ScalarRenderings value text → text.utf8ByteSize ≤ sequenceSizeLimit →
      StringRenders kind value (.ok (.string text))
  | oversizedScalar {kind : StringRender} {value : Lists.Value} {text : String} :
      ScalarRenderings value text → sequenceSizeLimit < text.utf8ByteSize →
      StringRenders kind value (.error (.sequenceSizeLimit text.utf8ByteSize))
  | excluded {kind : StringRender} {value : Lists.Value} :
      value.stringBytes? = none → (∀ text, ¬ ScalarRenderings value text) →
      StringRenders kind value (.error (.builtinType (.stringRender kind) value))

end Silmaril.Languages.Starlark.Functions.Builtins
