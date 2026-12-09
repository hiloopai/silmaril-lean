module

public import Silmaril.Languages.Starlark.Functions.Denotation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.RecursiveActivation

open Lists

/-- Explicit checked profile. Only the selected linked declaration indices
can re-enter. The limit bounds simultaneously active marked user functions,
not instructions, total calls, unmarked frames, builtin frames or Go stack
slots. `none` at the public loader boundary uses ordinary evaluation. -/
structure Config where
  declarations : List DeclarationId
  limit : Fin 65

/-- Ordinary permits, declaration marks and activation permits are disjoint.
Ignore out-of-table declarations and issue one mark per selected code, even
if the caller repeats an index. An empty selection has no effect. -/
def seed (size : Nat) (config : Config) : List DeclarationId :=
  let codes := List.range size
  let selected := codes.filter config.declarations.contains
  if selected.isEmpty then codes
  else (codes.filter fun id => !config.declarations.contains id) ++
    selected.map (size + ·) ++ List.range' (2 * size) config.limit.val

/-- Start a root with a fresh allowance. A child consumes its permit using
`withoutDeclaration`; its caller's context is reused on return or fault. -/
def run (program : Program) (config : Config) (code : Body) (state : State := {}) :
    Outcome Lists.Iteration.Flow :=
  denoteBody program (seed program.size config) code state

end Silmaril.Languages.Starlark.Functions.RecursiveActivation
