module

public import Silmaril.Semantics.Brookes.Divergence.Defs
public import Silmaril.Semantics.Brookes.Iteration.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Finite
import Silmaril.Proofs.Semantics.Brookes.Divergence.Observation
import Silmaril.Proofs.Semantics.Brookes.Divergence.Parallel

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y z r

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}

theorem Round.completed_pure (a : A) :
    (Round.pure (Store := Store) a).completed = Behavior.ret a :=
  Proofs.Semantics.Brookes.Divergence.completed_pure a

theorem Round.completed_atomic (f : Store → Store → A → Prop) :
    (Round.atomic f).completed = Behavior.atomic f :=
  Proofs.Semantics.Brookes.Divergence.completed_atomic f

theorem Round.completed_map (f : A → B) (round : Round Store A) :
    (round.map f).completed = round.completed.mapResult f :=
  Proofs.Semantics.Brookes.Divergence.completed_map f round

theorem Machine.completed_once (round : Round Store A) :
    (Machine.once round).completed none = round.completed :=
  Proofs.Semantics.Brookes.Divergence.completed_once round

/-- Independent finite execution paths, after closure, give exactly the
landed Brookes finite iterator on the same seed and rounds. -/
theorem Machine.completed_iterate (seed : Round Store X) (body : X → Round Store (A ⊕ X)) :
    (Machine.iterate seed body).completed none =
      seed.completed.bind (Behavior.iterate fun x => (body x).completed) :=
  Proofs.Semantics.Brookes.Divergence.completed_iterate seed body

variable {machine : Machine Store X A} {x : X} {initial : Store}

/-- The observation order within a run is literal list prefix. -/
theorem Machine.InfiniteRun.prefix_mono (run : machine.InfiniteRun x initial)
    {i j : Nat} (h : i ≤ j) : run.prefix i <+: run.prefix j :=
  Proofs.Semantics.Brookes.Divergence.prefix_mono run h

/-- Erasing silent steps preserves the single closed store in every prefix. -/
theorem Machine.InfiniteRun.prefix_runs (run : machine.InfiniteRun x initial) (n : Nat) :
    Runs initial (run.prefix n) (run.store n) :=
  Proofs.Semantics.Brookes.Divergence.prefix_runs run n

theorem Machine.InfiniteRun.productive_or_eventually_silent (run : machine.InfiniteRun x initial) :
    run.Productive ∨ ∃ n, ∀ k ≥ n, run.label k = .silent :=
  Proofs.Semantics.Brookes.Divergence.productive_or_eventually_silent run

/-- The finite projection preserves may refinement in the Brookes inclusion order. -/
theorem Machine.ObservationsLE.completed_le {p : Machine Store X A} {q : Machine Store Y A}
    {y : Y} (h : p.ObservationsLE x q y) : p.completed x ≤ q.completed y :=
  h.1

/-- Absence of behavior passes from the upper machine to the lower machine. -/
theorem Machine.ObservationsLE.noBehavior_of {p : Machine Store X A} {q : Machine Store Y A}
    {y : Y} (h : p.ObservationsLE x q y) (hq : q.NoBehavior y initial) :
    p.NoBehavior x initial :=
  Proofs.Semantics.Brookes.Divergence.noBehavior_of_observationsLE h hq

theorem Machine.parallel_steps_iff {left : Machine Store X A} {right : Machine Store Y B}
    {pair next : X × Y} {label : Label Store} :
    (left.parallel right).Steps pair label next ↔
      (left.Steps pair.1 label next.1 ∧ next.2 = pair.2) ∨
      (right.Steps pair.2 label next.2 ∧ next.1 = pair.1) :=
  Proofs.Semantics.Brookes.Divergence.parallel_steps_iff

/-- A returned pair requires an actual finite return path in each branch. -/
theorem Machine.parallel_finishes {left : Machine Store X A} {right : Machine Store Y B}
    {pair : X × Y} {trace : Trace Store} {a : A × B}
    (h : (left.parallel right).Finishes pair trace a) :
    (∃ l, left.Finishes pair.1 l a.1) ∧ (∃ r, right.Finishes pair.2 r a.2) :=
  Proofs.Semantics.Brookes.Divergence.parallel_finishes h

/-- The finite projection of machine parallel is the closed shuffle of the
finite projections, including all open words and returned pairs. -/
theorem Machine.completed_parallel (left : Machine Store X A) (right : Machine Store Y B)
    (x : X) (y : Y) :
    (left.parallel right).completed (x, y) = (left.completed x).parallel (right.completed y) :=
  Proofs.Semantics.Brookes.Divergence.completed_parallel left right x y

/-- Rebracketing scheduler controls preserves exact labels and stores, even
on infinite schedules that ignore enabled branches. -/
theorem Machine.parallel_assoc_infinite {Z : Type z} {C : Type r}
    (left : Machine Store X A) (right : Machine Store Y B) (third : Machine Store Z C)
    (x : X) (y : Y) (z : Z) (initial : Store) (labels : Nat → Label Store) (stores : Nat → Store) :
    (∃ run : ((left.parallel right).parallel third).InfiniteRun ((x, y), z) initial,
      run.label = labels ∧ run.store = stores) ↔
    (∃ run : (left.parallel (right.parallel third)).InfiniteRun (x, y, z) initial,
      run.label = labels ∧ run.store = stores) :=
  Proofs.Semantics.Brookes.Divergence.parallel_assoc_infinite left right third x y z initial labels stores

end Silmaril.Semantics.Brookes.Divergence
