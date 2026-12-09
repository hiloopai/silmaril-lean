module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

/-- One concrete table contains EmptyMain's actual driver and the checked
write/copy callee. The two installed f bodies are kept as separate definitions.
-/
def table : Program.Table := ((∅ : Program.Table).insert "main" main).insert "f" function

def program : OpenCall.Program := Program.denote table

def start : Example18.Pool := Guarded.EmptyMain.start

def ready : Example18.Pool := Guarded.EmptyMain.ready

def pointer : Source.Result := publicArg

/- A reached suffix expression is forbidden from dispatching the combined
  client's extra `main` entry. -/
def NoMain : Source.Expr → Prop
  | .val _ | .var _ | .initCall | .place _ | .alloc _ => True
  | .call fn arg => NoMain fn ∧ NoMain arg ∧ fn ≠ .val [.function "main"]
  | .endCall e | .deref e _ | .ref e | .copy e | .free e | .fork e => NoMain e
  | .proj a b | .conc a b | .binOp _ a b | .write a b => NoMain a ∧ NoMain b
  | .retag a b _ _ _ _ => NoMain a ∧ NoMain b
  | .letE _ a b => NoMain a ∧ NoMain b
  | .caseE e branches => NoMain e ∧ ∀ branch ∈ branches, NoMain branch
  | .whileE test body => NoMain test ∧ NoMain body

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
