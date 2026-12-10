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

/-- Realize a specified valuation at every key in a single local environment.
The same environment evaluates the erased guard for every program at sufficient fuel. -/
theorem admit_realizes {allowed : List Sym} {n : Nat} {e : Pexpr Codec.wireModel BaseType Sym}
    {xs : List Sym} {g : Preexec.Guard (Fin xs.length → Bool)} (h : admit allowed n e = some ⟨xs, g⟩)
    (v : Fin xs.length → Bool) :
    ∃ (env : Env) (guard : PE) (depth : Nat), Lowers (bindings xs) e guard g ∧
      (∀ i : Fin xs.length, env.lookup (xs.get i) = some (boolean (v i))) ∧
      ∀ (file : Program) (fuel : Nat), depth ≤ fuel →
        evalUpdate ∅ fuel file guard env = .ok (boolean (g v)) :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.admit_realizes h v

/-- The generated carrier has exactly the output range of the admitted local
expression over environments with Boolean values at the generated keys.
Every carrier valuation can be realized by a local environment. -/
theorem admit_output_iff (allowed : List Sym) (n : Nat) (e : Pexpr Codec.wireModel BaseType Sym)
    (xs : List Sym) (g : Guard (Fin xs.length → Bool)) (h : admit allowed n e = some ⟨xs, g⟩) :
    ∃ (e' : PE) (depth : Nat), Lowers (bindings xs) e e' g ∧
      ∀ (file : Program) (fuel : Nat), depth ≤ fuel → ∀ b : Bool,
        (∃ env : Env, (∀ i : Fin xs.length, ∃ bit : Bool, env.lookup (xs.get i) = some (boolean bit)) ∧
          evalUpdate ∅ fuel file e' env = .ok (boolean b)) ↔ ∃ v : Fin xs.length → Bool, g v = b :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.admit_output_iff allowed n e xs g h

end Silmaril.Cerberus.Bmc.CoreBoolSpine
