module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRemoveAffix.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringAffix.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- An anchored match removes one occurrence. Empty and absent affixes yield
the receiver. Every branch preserves the state reached at dispatch. -/
inductive StringAffixRemovals (state : State) (kind : StringAffix) (receiver : String) :
    Lists.Value → Outcome Lists.Value → Prop where
  | wrongType {value : Lists.Value} : (∀ text, value ≠ .string text) →
      StringAffixRemovals state kind receiver value (.error (.stringRemoveAffixType kind value) state)
  | empty : StringAffixRemovals state kind receiver (.string "") (.ok (.string receiver) state)
  | miss {affix : String} : affix ≠ "" →
      AffixTests kind receiver.toUTF8.data.toList affix.toUTF8.data.toList false →
      StringAffixRemovals state kind receiver (.string affix) (.ok (.string receiver) state)
  | removed {affix result : String} : affix ≠ "" →
      AffixTests kind receiver.toUTF8.data.toList affix.toUTF8.data.toList true →
      result.toUTF8 = (match kind with
        | .prefix => receiver.toUTF8.extract affix.toUTF8.size receiver.toUTF8.size
        | .suffix => receiver.toUTF8.extract 0 (receiver.toUTF8.size - affix.toUTF8.size)) →
      StringAffixRemovals state kind receiver (.string affix) (.ok (.string result) state)

end Silmaril.Languages.Starlark.Functions.Builtins
