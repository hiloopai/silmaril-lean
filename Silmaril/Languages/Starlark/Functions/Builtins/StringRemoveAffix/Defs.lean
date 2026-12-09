module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringAffix.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Remove exactly the given width at the selected end of the byte array. -/
def affixRemainder (kind : StringAffix) (bytes : ByteArray) (width : Nat) : ByteArray :=
  match kind with
  | .prefix => bytes.extract width bytes.size
  | .suffix => bytes.extract 0 (bytes.size - width)

/-- A checked string result is decoded only on a nonempty match. -/
def stringRemoveAffixQuery (kind : StringAffix) (receiver : String) : Lists.Value → Except Error Lists.Value
  | .string affix =>
    if affix = "" then .ok (.string receiver)
    else
      let bytes := receiver.toUTF8
      let candidate := affix.toUTF8
      if affixTest kind bytes.data.toList candidate.data.toList then
        decodeString (affixRemainder kind bytes candidate.size) (.invalidRemovedAffixUTF8 kind)
      else .ok (.string receiver)
  | value => .error (.stringRemoveAffixType kind value)

def stringRemoveAffixAt (kind : StringAffix) (receiver : String) (affix : Lists.Value) :
    Meaning Lists.Value :=
  fromExcept (stringRemoveAffixQuery kind receiver affix)

end Silmaril.Languages.Starlark.Functions.Builtins
