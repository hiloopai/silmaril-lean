module

public import Silmaril.Cerberus.Bmc.ScopedBody.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreSingleInput

open Core Preexec

/-- The recognized key supplies the unique ambient Boolean coordinate. -/
def inputBindings (input : Sym) : CoreGuard.Bindings Sym (Fin 1 → Bool) := fun s =>
  if s.key = input.key then some (fun v => v 0) else none

/-- Recognize a Boolean outer let whose RHS negates a free Boolean symbol.
The recognized symbol is the only ambient guard binding. Scoped lowering
checks every predicate and local let against that binding and its extensions.
This does not inspect or interpret action operands. -/
def lower {M : MemoryModel} {a : Type}
    (leaf : CoreAdapter.Path → Core.Action M a BaseType Sym → Option CoreAdapter.Leaf)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) :
    Option (Sym × Preexecution (Fin 1 → Bool)) :=
  match e with
  | .mk _ (.let_ (.mk _ (.base (some _, .boolean)))
      (.mk _ .boolean (.not (.mk _ .boolean (.sym input)))) _) =>
    (ScopedBody.lowerPreexec (inputBindings input) leaf e deps).toOption.map fun p => (input, p)
  | _ => none

end Silmaril.Cerberus.Bmc.CoreSingleInput
