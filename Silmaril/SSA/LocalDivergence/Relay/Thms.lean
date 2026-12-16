module

public import Silmaril.SSA.LocalDivergence.Relay.Round.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Positive.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Negative.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Retention

/-!
# Local actions do not guarantee forward divergence under projection

**Neel Krishnaswami** designed the pool calculus of *ssa-v2*.
This new counterexample uses his pinned steps, safety, locality and
observations. See NOTICES/KrishnaswamiSSA and docs/ssa/guides/ssa-local-divergence.md.

The projected rounds are equivalent at every admissible entry. At the initial
entry the source loop takes infinitely many steps with a growing chain of
workers. The target cannot diverge, even though it can choose any finite
capacity when it creates the first worker.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool
open scoped Pointwise

/-- Even the invariant on parts can be required to respect all renamings
that fix the program parameters. -/
theorem supports_J : Supports (↑params : Set ℤ) (J params) :=
  Proofs.Retention.supports_J

theorem supports_J' : Supports (↑params : Set ℤ) (J' params) :=
  Proofs.Retention.supports_J'

/-- Both rounds also preserve the invariants with the names of the owned
part required to be known. The more general entry test in `round_equiv`
already includes all such entries. -/
theorem named_unif :
    UnifHyp engine sem (Machine.namesPost (J params)) (Machine.namesPost (J' params))
      params source target project :=
  Proofs.Retention.named_unif

theorem initial_named : (initial, handling wire 0 false) ∈ Machine.namesPost (J params) params :=
  ⟨initial_mem, startOk.part⟩

/-- The feedback key need not occur in the parameters, retained tag or
parent's part. The projection therefore fails the name-retention premise. -/
theorem drops_name : ¬ KeepsNames params (J params) project :=
  Proofs.Retention.drops_name

/-- At this entry even the divergence clause alone fails. The single thread
starts with a free channel and the observer cannot move. -/
theorem not_forward_loop :
    ¬ Le engine sem params (Tree.dagger source initial) (Tree.dagger target (project initial))
      (handling wire 0 false) :=
  fun h => target_not_divAt ((showsLe_iff.mp h.shows still params () seed startTbl none
    le_rfl startOk (startFits _)).divAt () source_divAt)

/-- A closed witness against forward `DivAt` transfer. All actions are local.
The full two-way premise quantifies over every supported invariant entry.
The loops are distinguished at a named, fitting start by a silent observer. -/
theorem counterexample :
    (∀ a, engine.LocalAct a) ∧ UnifHyp engine sem J J' params source target project ∧
    (∀ D e p, params ⊆ D → Supports (↑D : Set ℤ) (Tree.ret e : Code Entry) → (e, p) ∈ J D →
      Pool.Equiv engine sem D (Tree.bind (source e) (Tree.rmap project)) (target (project e)) p) ∧
    ¬ KeepsNames params (J params) project ∧
    Supports (↑params : Set ℤ) (Tree.ret initial : Code Entry) ∧
    (initial, handling wire 0 false) ∈ J params ∧
    Pool.Start still params startTbl seed (handling wire 0 false) none () ∧
    Fits sem (start (Tree.dagger source initial)) (still.part ()) ∧
    Fits sem (start (Tree.dagger target (project initial))) (still.part ()) ∧
    DivAt engine sem still params (start (Tree.dagger source initial)) () () ∧
    ¬ DivAt engine sem still params (start (Tree.dagger target (project initial))) () () :=
  ⟨localAct, unif, fun _ _ _ => round_equiv, drops_name,
    fun π hπ => by rw [Tree.smul_ret, supports_initial π hπ],
    initial_mem, startOk, startFits _, startFits _, source_divAt, target_not_divAt⟩

end SSA.LocalDivergence.Relay
