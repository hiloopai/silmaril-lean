module

public import Silmaril.Languages.Starlark.Frontend.Location.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Modules.Resolve

/-- Original locations from the plain field assignment. The selector is not
an operand or a lexical name. -/
structure FieldAssignmentSite where
  name : String
  statement : Frontend.Span
  dot : Frontend.Span
  field : Frontend.Span
  rhs : Frontend.Span
  receiver : Frontend.Span
  deriving DecidableEq, Repr

end Silmaril.Languages.Starlark.Modules.Resolve
