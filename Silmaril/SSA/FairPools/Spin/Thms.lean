module

public import Silmaril.SSA.FairPools.Spin.Defs
import Silmaril.Proofs.SSA.FairPools.Spin.Labels
import Silmaril.Proofs.SSA.FairPools.Spin.Progress
import Silmaril.Proofs.SSA.FairPools.Spin.Examples
import Silmaril.Proofs.SSA.FairPools.Spin.Offers
import Silmaril.Proofs.SSA.FairPools.Spin.Cycle
import Silmaril.Proofs.SSA.FairPools.Spin.Contention
import Silmaril.Proofs.SSA.FairPools.Spin.Fork

/-!
# Fairness and starvation in Neel Krishnaswami's concurrent SSA

Stage 9 of *ssa-v2*, fork plan §§4, 7. The hypotheses on thread
selection and observation of memory are independent.
-/

public section

namespace SSA.FairPools.Spin
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : State A X} {i : Thr A} {B : Finset A} {p : Trace root X}

/-- Labels refine Stage 8 without changing any step or its fresh names. -/
theorem step_iff : RAModelBridge.Spin.Step root c B d ↔ ∃ i v, Tick root c i B d v :=
  Proofs.step

theorem advance_iff : Advance root c B d ↔ ∃ i, Takes root c i B d :=
  Proofs.advance

theorem retry_iff : Retry root c ↔ ∃ i ℓ r, Miss c i ℓ r :=
  Proofs.retry

theorem Miss.stale {ℓ : A} {r : ℕ} {w} (hm : Miss c i ℓ r)
    (hw : c.words.val ℓ = some w) (hf : w.state = .free) : r < w.past.tick :=
  Proofs.stale hm hw hf

theorem Trace.latest.propagates (h : p.latest) : p.propagates :=
  Proofs.propagates h

variable {m : Mode} {ℓ : A} {w : Word A} {t : ℕ}

/-- A waiter that retains access to a stable, free word until it wins
must eventually win. The hypotheses permit arbitrary behavior afterwards. -/
theorem Trace.stable_win (hf : p.fair .weak) (hp : p.propagates) (ho : w.state = .free)
    (h : ∀ k, t ≤ k → (∀ j, t ≤ j → j < k → ¬ p.wins i ℓ j) →
      Waiting (p.state k) i ℓ ∧ (p.state k).words.val ℓ = some w) :
    ∃ k, t ≤ k ∧ p.wins i ℓ k := by
  by_contra hn
  have hx := fun k hk => h k hk (fun j hj _ hw => hn ⟨j, hj, hw⟩)
  exact hn (Proofs.stable_win hf hp (fun k hk => (hx k hk).1) (fun k hk => (hx k hk).2) ho)

/-- The exceptional case is a frozen pool with a spinner and no abstract move. -/
theorem Trace.progress (hf : p.fair m) (hp : p.propagates) :
    Often (fun k => p.miss k = none) ∨
      ∃ t, BlockedSpin root (p.state t) ∧ ∀ k, t ≤ k → p.state k = p.state t :=
  Proofs.progress hf hp

/-- Stage 9 with the missing hypothesis on blocking made explicit.
The conclusion concerns abstract RA divergence over all schedules. -/
theorem FairDiverges.project (h : FairDiverges root m c) (hu : Unblocked root c) :
    RAModelBridge.Diverges root c.decode :=
  Proofs.reflected h hu

/-- A possible completion at every prefix of a total program rules out
a reachable blocked spin. -/
theorem unblocked_of_total {g : Heap A} {Q : Set (X × Heap A)}
    (ht : Total root c.decode g Q) : Unblocked root c :=
  Proofs.unblocked ht

theorem total_no_fair_divergence {g : Heap A} {Q : Set (X × Heap A)}
    (ht : Total root c.decode g Q) : ¬ FairDiverges root m c :=
  fun h => ht.finite (h.project (unblocked_of_total ht))

/-- With the Stage 7 current-view certificate the conclusion also holds
at Krishnaswami's original standard heap. -/
theorem FairDiverges.standard (h : FairDiverges root m c) (hu : Unblocked root c)
    (hc : Certified root c.decode) : (Std.model A).Mt.PoolDiverges c.pool c.mem.heap :=
  RAModelBridge.diverges_project hc (h.project hu)

/-! ## Independent counterexamples -/

/-- Strong thread fairness alone permits repeated stale misses on a free lock. -/
theorem stale_polls (root ℓ : A) :
    let c := poll root ℓ
    Unblocked root c ∧ ¬ RAModelBridge.Diverges root c.decode ∧
      ∃ p : Trace root PUnit, (∀ k, p.state k = c) ∧ p.fair .strong ∧ ¬ p.propagates :=
  Proofs.stale_polls root ℓ

/-- Latest-message probes alone can starve the holder that is ready to release. -/
theorem starved_release (root ℓ a : A) :
    let c := heldPool root ℓ (some a)
    Unblocked root c ∧ ¬ RAModelBridge.Diverges root c.decode ∧
      ∃ p : Trace root PUnit, (∀ k, p.state k = c) ∧ p.latest ∧ ¬ p.fair .weak :=
  Proofs.starved_release root ℓ a

/-- Both guarantees still permit spinning if nobody can release the lock. -/
theorem blocked (root ℓ : A) :
    let c := heldPool root ℓ none
    BlockedSpin root c ∧ ¬ RAModelBridge.Diverges root c.decode ∧
      ∃ p : Trace root PUnit, (∀ k, p.state k = c) ∧ p.fair .strong ∧ p.latest :=
  Proofs.blocked root ℓ

/-! ## Contention -/

/-- Keeping separate deadlines for advances and blocked probes also serves each recurrent id. -/
theorem Trace.tagged_fair (hs : p.tagged) : p.fair .strong :=
  Proofs.tagged_fair hs

/-- A recurrent opportunity to advance results in recurrent advancing turns. -/
theorem Trace.tagged_advances (hs : p.tagged) (hl : p.latest)
    (h : Often (fun k => ∃ B d, Takes root (p.state k) i B d)) :
    Often (fun k => p.pick k = i ∧ p.miss k = none) :=
  Proofs.tagged_advances hs hl h

/-- With the two deadlines and newest probes a persistent waiter wins if the lock
keeps opening. The waiting premise stops at the first win. -/
theorem Trace.contended_win (hs : p.tagged) (hl : p.latest)
    (ht : ∀ k, t ≤ k → (∀ j, t ≤ j → j < k → ¬ p.wins i ℓ j) → Waiting (p.state k) i ℓ)
    (ho : Often fun k => Waiting (p.state k) i ℓ → OpenAt (p.state k) ℓ) :
    ∃ k, t ≤ k ∧ p.wins i ℓ k :=
  Proofs.contended_win hs hl ht ho

/-- A waiter starves despite strong thread fairness and newest probes.
Alternatively, it even gets advancing opportunities but reads successive
stale publications, satisfying timestamp propagation. -/
theorem contention (root ℓ a : A) (b : Bool) :
    ∃ p : Trace root PUnit, p.state 0 = contest root ℓ a ∧ p.starves ℓ a ∧
      p.fair .strong ∧ p.propagates ∧ (if b then p.tagged else p.latest) :=
  Proofs.losing (Proofs.initial root ℓ a) b

/-- Both executions are reachable in the same closed fork/lock program,
with fresh and distinct thread and lock ids. -/
theorem fork_starvation (root : A) :
    ∃ ℓ a c d e, root ≠ ℓ ∧ root ≠ a ∧ ℓ ≠ a ∧
      Takes root (startRace root) Thr.main {ℓ} c ∧ Takes root c Thr.main ∅ d ∧
      Takes root d Thr.main {a} e ∧ ∀ b : Bool,
        ∃ p : Trace root PUnit, p.state 0 = e ∧ p.starves ℓ a ∧ p.fair .strong ∧
          p.propagates ∧ (if b then p.tagged else p.latest) :=
  Proofs.fork_starvation root

end
end SSA.FairPools.Spin
