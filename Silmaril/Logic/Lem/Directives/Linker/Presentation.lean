module

public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Reading checked annotations from a linked interface -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Elaboration

/-- The interface already contains the canonical key. Extract the
operation without resolving its source spelling in a later scope. -/
def operation : Surface.Directive → Option (Surface.Component × Admin)
  | .compileMessage _ _ text => some (.function, .message text)
  | .termination _ _ auto => some (.function, .termination auto)
  | .renameModule _ x => some (.mod, .rename x.val)
  | .rename _ kind _ x => some (kind, .rename x.val)
  | .asciiRep ts .field _ x => some (.field, .ascii x (ts == .all))
  | .asciiRep ts .function _ x => some (.function, .ascii x (ts == .all))
  | _ => none

theorem Metadata.operation {s d sym op} (h : Metadata s d sym op) :
    operation d = some (sym.kind, op) := by cases h <;> rfl

/-- Rows in one namespace are newest first. Different components can
share a spelling. Restrict both the target and the component. -/
def operations (ns : Namespace) (t : Surface.Target) (sym : Subject) : List Admin :=
  (annotations ns sym.key).filterMap fun
    | .spec _ (some name) _ => if sym.kind == .function then some (.ascii name true) else none
    | .directive d => do
      guard (installs t d)
      let (k, op) ← operation d
      guard (k == sym.kind)
      return op
    | _ => none

/-- Read each setting independently from a newest-first history. -/
def latest (kind : Surface.Component) (ops : List Admin) : Presentation :=
  { renamed := ops.findSome? fun
      | .rename name => some (if kind == .mod then name.capitalize else name)
      | _ => none
    message := ops.findSome? fun | .message msg => some msg | _ => none
    automatic := ops.findSome? fun | .termination auto => some auto | _ => none
    ascii := ops.findSome? fun | .ascii name _ => some name | _ => none }

/-- Query a file's or nested module's exports, or a visible lexical
scope. Overlay can repeat the same module, so read the latest value
of each setting directly. Duplicate rename checks occur at installation. -/
def presentation (ns : Namespace) (t : Surface.Target) (sym : Subject) : Presentation :=
  latest sym.kind (operations ns t sym)

end Silmaril.Logic.Lem.Directives.Linker
