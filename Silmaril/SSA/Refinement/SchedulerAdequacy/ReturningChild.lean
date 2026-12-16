module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.ReturningDefs
public import Silmaril.SSA.Refinement.SchedulerAdequacy.Thms
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Reservation
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Unreachable
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Deposit
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Turns

/-! # Why the no-fault order alone does not give scheduler adequacy

Independent Silmaril example for **Neel Krishnaswami**’s *ssa-v2*,
`notes/concurrent/refinement.md` §§4.6, 4.11–4.12. See
[the guide](../../../../docs/ssa/ssa-v2/comparisons/scheduler-adequacy.md)
and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.SchedulerAdequacy.ReturningChild

open Nom SepAlg Pool Outbox.N5 ClosedOutcomes
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {M : Machine A (Std.modelD16 A).sig (Heap A)} {l t a : A} {g p z : Resources A}
  {r r' : A → Code A} {D B N : Finset A}
  {σ τ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) PUnit}

local notation "sem" => Std.Fml.sem
local notation "owned" => part l (Val.num 0)
local notation "idle" => Pool.Env.still PUnit g

/-! ## Annotated pools -/

/-- A join cannot put a second copy of the parent's exclusive cell in the parent.
This holds in any fitting pool, regardless of the environment or history. -/
theorem no_join {k : Code A} (fit : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (joinN a k, p)) (reserve : Join owned (hdl (Heap A) a (zero l)) p) :
    ¬ Step M sem σ g t B N τ :=
  Proofs.no_join fit ht reserve

/-- The continuation behind the join is arbitrary. Only support of the
whole tree is required to put it on the no-fault domain. -/
theorem domain (hc : Supports (↑D : Set A) (spawn l r)) :
    NoFault.Domain M sem (fun _ => ∅) D (spawn l r) owned :=
  Proofs.domain hc

/-- Mutual refinement with all five open tests, including exact joint deadlock. -/
theorem equivalence (hc : Supports (↑D : Set A) (spawn l r)) (hd : Supports (↑D : Set A) (spawn l r')) :
    NoFault.EquivS M sem (fun _ => ∅) D (spawn l r) (spawn l r') owned :=
  Proofs.equivalence hc hd

/-- No run empties the live pool, even with a moving environment. -/
theorem no_end {E : Pool.Env A (Heap A) (Std.Fml A) PUnit} {T : Tbl A (Heap A) (Std.Fml A)}
    {o : Option (Std.Fml A)} {q q' : E.Q} :
    ¬ Ends M sem E D (Cfg.one T t (spawn l r) owned o) q τ q' :=
  Proofs.no_end

/-- Beside a still observer, neither bottom nor an infinite run is reachable. -/
theorem no_div : ¬ DivAt M sem idle D (Cfg.closed t (spawn l r) owned) .unit .unit :=
  Proofs.no_div

/-- The empty-action exception to P5 cannot occur, even for a machine without I0. -/
theorem no_empty : ¬ ReachesEmpty M sem g D (Cfg.closed t (spawn l r) owned) :=
  Proofs.no_empty

/-- At the very same dead endpoint, the child has returned, its table entry
still says running and the sole live thread is the principal. -/
theorem child_result (fit : Fits sem (Cfg.closed t (spawn l r) owned) g) :
    ∃ B K ρ a, RunG M sem g D (Cfg.closed t (spawn l r) owned) B K ρ ∧
      a ≠ t ∧ ρ.out.val a = some (.unit, emp) ∧ ρ.th.val a = some (zero l, .running) ∧
      ρ.pool.dom = {t} ∧ (sys M sem idle).Dead (K, ρ, .unit) :=
  Proofs.child_result fit

theorem stuck (fit : Fits sem (Cfg.closed t (spawn l r) owned) g) :
    StuckAt M sem idle D (Cfg.closed t (spawn l r) owned) .unit .unit := by
  obtain ⟨B, K, ρ, _, run, _, _, _, live, dead⟩ := child_result (M := M) (D := D) fit
  exact ⟨K, ρ, reach_still_iff.mpr ⟨B, run⟩, by simp [live], dead⟩

theorem not_principal (fit : Fits sem (Cfg.closed t (spawn l r) owned) g) :
    ¬ PrincipalAt M sem t g D (spawn l r) owned := by
  obtain ⟨_, _, _, _, run, ne, out, _⟩ := child_result (M := M) (D := D) fit
  exact fun h => ne (Finset.mem_singleton.mp (h _ _ _ run (FMap.mem_dom_of_eq_some out)))

/-- The child has a return leaf immediately below its fork edge. -/
theorem not_childStops : ¬ Tree.ChildStops (spawn l r) :=
  fun h => (Tree.ChildStops.child h).ne_ret .unit rfl

/-- The universal post relaxes the value test but still checks the id. -/
theorem not_returns (Q : Finset A → Set (PUnit × Resources A)) :
    ¬ Outbox.Returns M sem Q (fun _ => ∅) D (spawn l r) owned :=
  Proofs.not_returns Q

/-- No indexed return post suffices at an empty stop post. This also rules
out validity for the universal return post. -/
theorem not_validRuns (Q : Finset A → Set (PUnit × Resources A)) :
    ¬ ValidRuns M sem Q (fun _ => ∅) D (spawn l r) owned :=
  fun h => not_returns Q fun E _ K q i T o sub start stop fit B ρ u run =>
    (h.runs E K q i T o sub start stop fit B ρ u run).out

/-- In particular, the earlier safety domain of §4.6 excludes these trees. -/
theorem not_safe : ¬ M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (spawn l r) owned :=
  fun h => not_validRuns _ (Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) h)

/-! ## Erased schedulers -/

theorem supports_once (hl : l ∈ D) : Supports (↑D : Set A) (once l) :=
  Proofs.supports_once hl

theorem supports_spin (hl : l ∈ D) : Supports (↑D : Set A) (spin l) :=
  Proofs.supports_spin hl

theorem supports_twice (hl : l ∈ D) : Supports (↑D : Set A) (twice l) :=
  Proofs.supports_twice hl

/-- The full outcome set at any heap. The fresh id does not escape. -/
theorem observed_once (eqv : M.Equivariant) (l : A) (w : Heap A) :
    observed M (once l) w = {.exit (Res.mk ∅ (.unit, w))} :=
  Proofs.observed_once eqv l w

/-- The sole observation is divergence. There are no exits, faults or deadlocks. -/
theorem observed_spin (eqv : M.Equivariant) (l : A) (w : Heap A) :
    observed M (spin l) w = {.diverge} :=
  Proofs.observed_spin eqv l w

/-- The second join requests the thread already dropped by the first. -/
theorem faults_twice (eqv : M.Equivariant) (l : A) (w : Heap A) :
    .fault ∈ observed M (twice l) w :=
  Proofs.faults_twice eqv l w

/-- Neither direction of P6 follows from the five open comparisons on
the raw no-fault domain. Both erased schedulers exclude faults. -/
theorem incomparable (eqv : M.Equivariant) (hl : l ∈ D) (w : Heap A) :
    NoFault.EquivS M sem (fun _ => ∅) D (once l) (spin l) owned ∧
      .fault ∉ observed M (once l) w ∧ .fault ∉ observed M (spin l) w ∧
      ¬ observed M (once l) w ⊆ observed M (spin l) w ∧
      ¬ observed M (spin l) w ⊆ observed M (once l) w := by
  refine ⟨equivalence (supports_once hl) (supports_spin hl), ?_⟩
  simp [observed_once eqv, observed_spin eqv]

/-- The same raw open equivalence can also change scheduler fault freedom. -/
theorem fault_gap (eqv : M.Equivariant) (hl : l ∈ D) (w : Heap A) :
    NoFault.EquivS M sem (fun _ => ∅) D (once l) (twice l) owned ∧
      .fault ∉ observed M (once l) w ∧ .fault ∈ observed M (twice l) w :=
  ⟨equivalence (supports_once hl) (supports_twice hl), by simp [observed_once eqv], faults_twice eqv l w⟩

end SSA.Refinement.SchedulerAdequacy.ReturningChild
