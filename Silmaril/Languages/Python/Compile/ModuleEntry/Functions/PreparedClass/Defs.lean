module

public import Silmaril.Languages.Python.Source.Syntax.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.ClassStatement.Defs

/-! # A separately checked module-level class body

`LocatedBody` is supplied by the source bridge for a direct module child.
Header evaluation and obtaining the exact dictionary are separate phases. -/

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass

open Core.Closure.Class.Prepared (Plan Read ordinary readable)

structure LocatedBody where
  declaration : Source.Stmt
  firstLine : Nat

private def read? : Source.Expr → Option Read
  | .integer value => some (.atom (.int value))
  | .boolean value => some (.atom (.bool value))
  | .none_ => some (.atom .none)
  | .text points => (Core.Text.ofPoints? points).map fun text => .atom (.text text)
  | .name name => if readable name then some (.name name) else none
  | _ => none

private def body? : List Source.Stmt → Option (List (String × Read))
  | [] => some []
  | .pass :: rest => body? rest
  | .assignTargets [.name name] value :: rest => do
    if !ordinary name then none else
      return (name, ← read? value) :: (← body? rest)
  | _ => none

/-- Module-level qualname is the declaration name in this restricted
undecorated profile. Pass and scalar assignments need no class cell and
cannot contribute an entry to `__static_attributes__`. The header's
keywords are not interpreted or evaluated by this phase. -/
def check? : LocatedBody → Option Plan
  | ⟨.classDef name [] body [] _ _, firstLine⟩ => do
    if firstLine == 0 || body.length > 32 then none else
      return ⟨name, firstLine, ← body? body⟩
  | _ => none

open Core.Closure.Executor (PreparedArgument)
open Core.Closure.Executor.ClassPrepare (Header)

private def headerValue? : Source.Expr → Option (PreparedArgument ⟨0, 0, 0⟩)
  | .name name => if name == "__debug__" then none else some (.name (.global name))
  | .call (.name name) [] | .callWith (.name name) [] =>
    if name == "__debug__" then none else some (.nullaryCall (.global name))
  | expression => do
    let .atom atom ← read? expression | none
    return .atom atom

/-- The separate header phase preserves the source order of explicit keyword
expressions. It does not admit positional bases, stars, keyword expansions,
decorators, or arbitrary calls. The body is checked independently. -/
def checkHeader? : LocatedBody → Option (Header ⟨0, 0, 0⟩)
  | ⟨.classDef name [] _ [] keywords _, _⟩ => do
    let checked ← keywords.mapM fun (key, expression) => do
      let name ← key
      return (name, ← headerValue? expression)
    let header : Header ⟨0, 0, 0⟩ := ⟨name, checked⟩
    if header.valid then some header else none
  | _ => none

/-- Keep the existing singleton-metaclass profile disjoint; it is never
retried as an active hook path after a reached failure. -/
def checkStatement? (located : LocatedBody) : Option Core.Closure.Executor.ClassStatement.Plan := do
  let header ← checkHeader? located
  let body ← check? located
  unless header.keywords.length > 1 && !Core.Closure.Class.reserved header.name do none
  if body.assignments.any (fun (_, read) => match read with | .name "__debug__" => true | _ => false) then none else
    return ⟨header, body⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass
