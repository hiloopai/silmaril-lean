module

public import Silmaril.Cerberus.Bmc.CoreGuard.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreGuard.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreGuard

open Core Preexec
open Core.Dynamics hiding Bindings

/-- A successful guard agrees pointwise with the existing concrete pure
expression evaluator on the annotation-erased predicate, at sufficient depth
and in any environment realizing the supplied Boolean bindings. The bound
is independent of the valuation, program and environment. -/
theorem produce_sound {σ : Type} (ρ : Bindings Sym σ) (e : Pexpr Codec.wireModel BaseType Sym)
    (g : Guard σ) (h : produce ρ e = some g) :
    ∃ (e' : PE) (n : Nat), Lowers ρ e e' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ s b, ρ s = some b → env.lookup s = some (boolean (b v))) →
        evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) :=
  Proofs.Cerberus.Bmc.CoreGuard.produce_sound ρ e g h

end Silmaril.Cerberus.Bmc.CoreGuard
