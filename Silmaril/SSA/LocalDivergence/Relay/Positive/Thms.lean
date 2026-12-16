module

public import Silmaril.SSA.LocalDivergence.Relay.Positive.Defs
public import Silmaril.SSA.LocalDivergence.Relay.ParentRun.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Positive

/-!
# Source divergence in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

/-- One coherent sequence of feedback boundaries, connected by nonempty runs.
After round `k` (counting from zero) at least `k + 2` threads are active. -/
theorem source_growth :
    ∃ f : ℕ → Finset ℤ × Config Unit, f 0 = (params, start (Tree.dagger source initial)) ∧
      ∀ k, Path (f k).1 (f k).2 (f (k + 1)).1 (f (k + 1)).2 ∧
        k + 2 ≤ (f (k + 1)).2.pool.dom.card ∧ ∃ m r x, OnWire (f (k + 1)).2 m ∧
          ParentAt (f (k + 1)).2 (k + 1) (loopS (k + 1, r) x) :=
  Proofs.Positive.source_growth

/-- The source needs no prefix of environment moves. -/
theorem source_div : (Pool.sys engine sem still).Div (params, start (Tree.dagger source initial), ()) :=
  Proofs.Positive.source_div

/-- The source diverges beside the silent environment. Each round forks
a linked worker and routes a new certificate back to the parent. -/
theorem source_divAt :
    Pool.DivAt engine sem still params (start (Tree.dagger source initial)) () () :=
  ⟨params, _, .refl _, source_div⟩

end SSA.LocalDivergence.Relay
