module

public import Silmaril.Cerberus.Core.Dynamics.Defs

@[expose] public section
namespace Silmaril.Cerberus.Core.BoundSequence
open Dynamics

/-- The stack below a bound RHS of a strong sequence. The continuation
retains the environment from before the RHS, not an inner weak binder. -/
def frames (pat : Pattern Sym) (tail : EE) (env : Env) (outer : List Frame) : List Frame :=
  .bound :: .strongBind pat tail env :: outer

end Silmaril.Cerberus.Core.BoundSequence
