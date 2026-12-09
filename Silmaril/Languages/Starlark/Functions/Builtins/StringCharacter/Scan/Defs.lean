module

public import Init.Data.String.TakeDrop

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

/-- A nonempty string passes when every scalar is accepted in encounter order. -/
def scanStringScalars (accepts : Char → Bool) (text : String) : Bool :=
  !text.isEmpty && text.all accepts

end Silmaril.Languages.Starlark.Functions.Builtins
