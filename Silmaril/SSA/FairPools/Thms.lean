module

public import Silmaril.SSA.FairPools.Defs
import Silmaril.Proofs.SSA.FairPools.Scheduling
import Silmaril.Proofs.SSA.FairPools.Realization
import Silmaril.Proofs.SSA.FairPools.Growth
import Silmaril.Proofs.SSA.FairPools.Finite
import Silmaril.Proofs.SSA.FairPools.Infinite
import Silmaril.Proofs.SSA.FairPools.Extend
import Silmaril.Proofs.SSA.FairPools.Waiting

/-!
# Fair growing pools in Neel Krishnaswami's concurrent SSA

Stage 9 of *ssa-v2*, `notes/lab-assertions-fork.md` §§4, 7.
See `docs/ssa/guides/ssa-fair-pools.md` for hypotheses and attribution.
-/

public section

namespace SSA.FairPools

variable {ι : Type*} {E : ℕ → ι → Prop} {a : ℕ → ι}

theorem Strong.weak (h : Strong E a) : Weak E a :=
  fun i n he => h i (fun k => ⟨max k n, le_max_left _ _, he _ (le_max_right _ _)⟩) n

/-- A continuously eligible owner, possibly transferring an obligation
at decreasing rank, must eventually discharge it. -/
theorem Weak.discharge {pending : ℕ → Prop} {owner : ℕ → ι} {rank : ℕ → ℕ}
    (hf : Weak E a) (h : Obligation pending owner a rank)
    (he : ∀ k, pending k → E k (owner k)) (t : ℕ) : ∃ k, t ≤ k ∧ ¬ pending k :=
  Proofs.weak_discharge hf h he t

/-- With strong fairness it suffices for the owner of a persistent
obligation to be eligible infinitely often. -/
theorem Strong.discharge {pending : ℕ → Prop} {owner : ℕ → ι} {rank : ℕ → ℕ}
    (hf : Strong E a) (h : Obligation pending owner a rank)
    (he : Often fun k => pending k → E k (owner k)) (t : ℕ) : ∃ k, t ≤ k ∧ ¬ pending k :=
  Proofs.strong_discharge hf h he t

variable [DecidableEq ι] {P F : ℕ → Finset ι} {m : Mode}

/-- The deadline scheduler is fair for arbitrarily growing and shrinking enabled sets. -/
theorem Scheduled.fair (hs : Scheduled m F a) : m.fair (fun n i => i ∈ F n) a :=
  Proofs.scheduled_fair hs

/-- Ageing only enabled threads still gives weak fairness in a growing pool. -/
theorem Ageing.weak {z : ℕ → ι → ℤ} (hs : Ageing P F a z) : Weak (fun n i => i ∈ F n) a :=
  Proofs.ageing_weak hs

/-- Both forms of fairness have exact operational characterizations,
without a bound on the population or the number of turns. -/
theorem scheduled_iff : Scheduled m F a ↔ (∀ n, a n ∈ F n) ∧ m.fair (fun n i => i ∈ F n) a :=
  ⟨fun h => ⟨fun n => (h.choose_spec n).1.1, h.fair⟩,
    fun ⟨ha, hf⟩ => Proofs.fair_scheduled ha hf⟩

/-- One newcomer per turn suffices for starvation under enabled-only
ageing. This is a counterexample on availability traces. -/
theorem ageing_starvation :
    ∃ a z, Ageing (fun n => Finset.range (n + 2)) growing a z ∧
      Often (fun n => 0 ∈ growing n) ∧ (∀ n, a n ≠ 0) :=
  Proofs.starvation

/-- Arbitrary finite traces of enabled decisions can be replayed. -/
theorem allowed_iff {l : List (Finset ι × ι)} : Allowed m l ↔ ∀ b ∈ l, b.2 ∈ b.1 :=
  Proofs.allowed

/-! ## Adequacy for the original scheduler -/

open Nom
universe u

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i : Thr A} {B : Finset A}
  {c d : St A S X × W} {l : List (Finset (Thr A) × Thr A)} {x : X}

/-- Forgetting the id gives exactly Krishnaswami's pool steps. -/
theorem poolStep_iff : M.PoolStep s w B t v ↔ ∃ i, Round M (s,w) i B (t,v) :=
  ⟨Proofs.step_round, fun ⟨_, r⟩ => Proofs.round_step r⟩

theorem History.allowed (h : History M c l B d) (m : Mode) : Allowed m l :=
  allowed_iff.2 (Proofs.history_ok h)

theorem selects_iff : Selects M m c t v i ↔ M.PoolReaches c.1 c.2 t v ∧ t.Enabled i :=
  Proofs.selects

/-- Exact bound names, result and final world at the pool level. -/
theorem exits_iff : Exits M m (s,w) B x v ↔ M.PoolExits s w B x v :=
  Proofs.exits

theorem faults_iff : Faults M m (s,w) ↔ M.PoolFaults s w :=
  Proofs.faults

/-- At the tree level the results agree modulo Krishnaswami's binding of fresh names. -/
theorem exitsTo_run_iff (hE : M.Equivariant) {o : Res A (X × W)} :
    M.withSched.ExitsTo (run s) w o ↔ ∃ B x v, Exits M m (s,w) B x v ∧ o = Res.mk B (x,v) := by
  simp only [exits_iff, Machine.exitsTo_run_iff hE]

theorem faults_run_iff (hE : M.Equivariant) : Faults M m (s,w) ↔ M.withSched.Faults (run s) w :=
  faults_iff.trans (Machine.faults_run_iff hE).symm

/-- The fork plan's infinite-run equivalence needs the reachable-bottom alternative. -/
theorem diverges_iff : Diverges M m c ↔ ReachesBottom M c ∨ FairPath M m c :=
  Proofs.divergence

theorem diverges_iff_fairPath (h : ¬ ReachesBottom M c) : Diverges M m c ↔ FairPath M m c := by
  rw [diverges_iff, or_iff_right h]

theorem Diverges.run (hE : M.Equivariant) (h : Diverges M m (s, w)) :
    M.withSched.Diverges (SSA.run s) w :=
  Machine.diverges_of_poolDiverges hE (Proofs.erase h)

/-- A one-thread pool already refutes the unqualified equivalence. -/
theorem bottom_no_path (m : Mode) (M : Machine A S W) (w : W) :
    let s := St.init (⊥ : Tree (thrSig A S).R X)
    Diverges M m (s, w) ∧ ¬ ∃ p a, Path M (s, w) p a :=
  Proofs.bottom m M w

/-- Faults, name-bound exits and the exact criterion for retaining divergence. -/
theorem runFair_eq (hE : M.Equivariant) :
    runFair M m s w = (M.withSched.out (run s) w).map
      (fun O => {v ∈ O | v = none → ReachesBottom M (s,w) ∨ FairPath M m (s,w)}) :=
  Proofs.out hE

/-- Any finite history extends to a pool that can finish, fault, block
or reach bottom, or to a strongly fair schedule with the same choices.
There need not be an infinite extension of a finite history. -/
theorem History.extend (h : History M c l B d) :
    (∃ xs K e, History M d xs K e ∧ CanStop M e) ∨
      ∃ p a, Path M c p a ∧ Scheduled .strong (fun n => (p n).1.enabled) a ∧
        p l.length = d ∧ ∀ n (hn : n < l.length), l[n] = ((p n).1.enabled, a n) :=
  Proofs.extend_history h

end SSA.FairPools
