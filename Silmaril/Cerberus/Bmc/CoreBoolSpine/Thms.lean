module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine

open Core Core.Dynamics Preexec

/-- Every admitted bounded pure let spine agrees with its corresponding
concrete erased expression. The caller supplies only the concrete Boolean
values of the generated keys; agreement for shadowed bindings is derived.
The fuel bound is uniform in the program, valuation, and environment. -/
theorem admit_sound (allowed : List Sym) (n : Nat) (e : Pexpr Codec.wireModel BaseType Sym)
    (xs : List Sym) (g : Guard (Fin xs.length → Bool)) (h : admit allowed n e = some ⟨xs, g⟩) :
    ∃ (e' : PE) (depth : Nat), Lowers (bindings xs) e e' g ∧
      ∀ (file : Program) (env : Env) (v : Fin xs.length → Bool) (fuel : Nat),
      depth ≤ fuel →
      (∀ i : Fin xs.length, env.lookup (xs.get i) = some (boolean (v i))) →
      evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.admit_sound allowed n e xs g h

end Silmaril.Cerberus.Bmc.CoreBoolSpine
