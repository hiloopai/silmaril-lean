module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # Module declarations of a single Lem block -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- Only local definitions and aliases count for duplicate module checks. -/
def moduleBinder : Surface.DeclNode → Option String
  | .moduleDef n _ | .moduleAlias n _ => some n.val
  | _ => none

/-- These actions can also export inherited module names. -/
def includesModules : Surface.DeclNode → Bool
  | .modules .includeOnly _ | .modules .includeImport _ => true
  | _ => false

end Silmaril.Logic.Lem.Elaboration
