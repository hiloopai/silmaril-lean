module

public import Silmaril.Cerberus.Bmc.ConcreteSelection.Defs
public import Silmaril.Cerberus.Bmc.ScopedBody.Defs
import Silmaril.Proofs.Cerberus.Bmc.ConcreteSelection.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteSelection

open Core.Dynamics Preexec

/-- The concrete traversal is deterministic at a fixed depth and environment. -/
theorem collects_unique {leaf : Leaves} {file : Program} {fuel : Nat} {env : Env}
    {p : CoreAdapter.Path} {e : TypedBody} {xs ys : List ActionId}
    (h : Collects leaf file fuel env p e xs) (h' : Collects leaf file fuel env p e ys) : xs = ys :=
  Proofs.Cerberus.Bmc.ConcreteSelection.collects_unique h h'

/-- A successful strict lowering has unique occurrence IDs. With agreement in
only the outer environment and sufficient pure evaluation depth, the concrete
traversal selects exactly the IDs retained by the pre-execution activity filter.
The depth bound is uniform in the program, environment and valuation. -/
theorem active_ids {σ : Type} (ρ : CoreGuard.Bindings Sym σ) (leaf : Leaves) (e : TypedBody)
    (deps : DependencyCandidates) (out : Preexecution σ)
    (h : ScopedBody.lowerPreexec ρ leaf e deps = .ok out) :
    idsUnique out ∧ ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
      (∀ s g, ρ s = some g → env.lookup s = some (boolean (g v))) →
      ∃ xs, Collects leaf file fuel env [] e xs ∧
        ∀ id, id ∈ xs ↔ id ∈ (ids out).filter (activeB out v) :=
  Proofs.Cerberus.Bmc.ConcreteSelection.active_ids ρ leaf e deps out h

end Silmaril.Cerberus.Bmc.ConcreteSelection
