module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples
import Silmaril.Proofs.SSA.FairPools.Polling.Loop
import Silmaril.Proofs.SSA.FairPools.Polling.Flag
import Silmaril.Proofs.SSA.FairPools.Polling.Publication
import Silmaril.Proofs.SSA.FairPools.Polling.Program
import Silmaril.Proofs.SSA.FairPools.Polling.Steps
import Silmaril.Proofs.SSA.FairPools.Polling.Examples
import Silmaril.Proofs.SSA.FairPools.Polling.Prefix

/-! # Fair polling of ordinary data in Neel Krishnaswami's release/acquire memory -/

public section
namespace SSA.FairPools.Polling
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root a x : A}
  {c d : State A X} {i : Thr A} {B : Finset A} {o : Option (A × ℕ)}
  {p : Trace root PUnit} {obs : ℕ → Option ℕ}

/-- These observations neither add nor remove possible data reads. -/
theorem read_iff {κ} (ht : c.pool.tree i = some (Tree.node (load x) κ)) :
    FairPools.Spin.Tick root c i B d o ↔ B = ∅ ∧ o = none ∧ ∃ r, Sample root c i x r d :=
  ⟨Proofs.observes ht, by rintro ⟨rfl, rfl, _, h⟩; exact Proofs.takes h⟩

theorem samples_exist (p : Trace root X) (i : Thr A) (x : A) : ∃ f, Samples p i x f :=
  Proofs.samples p i x

/-- In a well-formed memory a read of a live address always admits
the newest message. -/
theorem current {κ} (ht : c.pool.tree i = some (Tree.node (load x) κ))
    (hw : c.mem.WF) (hx : x ∈ c.mem.heap.dom) : ∃ d, Sample root c i x (c.mem.clock.ts x) d :=
  Proofs.current ht hw hx

theorem Latest.propagates {q : Trace root X} (h : Latest q x obs) : Propagates q x obs := by
  rintro b ⟨t, ht⟩
  exact ⟨t, fun k r hk he => (h k r he).symm ▸ (ht k hk).2⟩

/-- A live polling thread eventually observes the stable publication and returns.
There is no latency bound and no hypothesis on CAS probes. -/
theorem returns {n : ℕ} (ht : (p.state n).pool.tree i = some (loop x))
    (hw : (p.state 0).mem.WF) (hf : p.fair .weak) (hs : Samples p i x obs)
    (hm : Propagates p x obs) (ho : Signalled p x) :
    ∃ k r U, n ≤ k ∧ p.pick k = i ∧ obs k = some r ∧
      ((p.state k).mem.log x).msg r = some (.num 1, U) ∧
      (p.state (k + 1)).pool.tree i = some (Tree.ret PUnit.unit) :=
  Proofs.returns ht hw hf hs hm ho

/-! ## Every weakly fair execution of the forked program -/

/-- Weak scheduling forces the fresh child to publish, even without read propagation.
The write may use any positive timestamp. -/
theorem flag_publishes (h0 : p.state 0 = startFlag root x) (hf : p.fair .weak) :
    ∃ a t b, root ≠ a ∧ x ≠ a ∧ p.names 0 = {a} ∧ 0 < t ∧ p.pick t = .inl a ∧
      0 < b ∧ p.state (t + 1) = afterWrite root a x b :=
  Proofs.flag_publishes h0 hf

/-- The parent eventually reads the exact timestamp written by the fresh child.
No separate hypotheses about publication, memory validity or the child’s reads are needed. -/
theorem flag_returns (h0 : p.state 0 = startFlag root x) (hf : p.fair .weak)
    (hs : Samples p Thr.main x obs) (hm : Propagates p x obs) :
    ∃ a t b k, root ≠ a ∧ x ≠ a ∧ p.names 0 = {a} ∧ 0 < t ∧ p.pick t = .inl a ∧
      0 < b ∧ p.state (t + 1) = afterWrite root a x b ∧ t < k ∧
      p.pick k = Thr.main ∧ obs k = some b ∧
      (p.state (k + 1)).pool.tree Thr.main = some (Tree.ret PUnit.unit) :=
  Proofs.flag_returns h0 hf hs hm

/-! ## Independent counterexamples and arbitrarily delayed success -/

/-- Reach the example state using an actual fresh fork and one child write. -/
theorem fork_write (root x : A) :
    ∃ a d, root ≠ a ∧ x ≠ a ∧ Takes root (startFlag root x) Thr.main {a} d ∧
      Takes root d (.inl a) ∅ (afterWrite root a x 1) :=
  Proofs.fork_write root x

/-- The stale read and the child read repeat the exact state.
A current parent read returns and advances its view. -/
theorem alternatives (h : root ≠ a) :
    let c := afterWrite root a x 1
    c.mem.WF ∧ c.pool.tree Thr.main = some (loop x) ∧
      Sample root c Thr.main x 0 c ∧ Sample root c (.inl a) x 1 c ∧
      ∃ d, Sample root c Thr.main x 1 d ∧ d.pool.tree Thr.main = some (Tree.ret PUnit.unit) ∧
        (d.mem.view (.inl root)).ts x = 1 :=
  Proofs.alternatives h

/-- Alternate threads forever. The parent fails propagation for every labelling
of its reads, even though scheduling is strongly fair and there are no CAS misses. -/
theorem stale_forever (h : root ≠ a) :
    ∃ p : Trace root PUnit, (∀ k, p.state k = afterWrite root a x 1) ∧
      p.fair .strong ∧ p.latest ∧ Signalled p x ∧
      (∀ k, p.pick (2 * k) = Thr.main ∧ p.pick (2 * k + 1) = .inl a) ∧
      ∀ f, Samples p Thr.main x f → ¬ Propagates p x f :=
  Proofs.stale_forever h

/-- Only the child runs. All data reads see the newest message.
The continuously eligible parent is never selected. -/
theorem starved_reader (h : root ≠ a) :
    ∃ p : Trace root PUnit, (∀ k, p.state k = afterWrite root a x 1 ∧ p.pick k = .inl a) ∧
      ¬ p.fair .weak ∧ Signalled p x ∧
      Samples p (.inl a) x (fun _ => some 1) ∧ Latest p x (fun _ => some 1) ∧
      Samples p Thr.main x (fun _ => none) ∧ Latest p x (fun _ => none) :=
  Proofs.starved_reader h

/-- Both fairness conditions hold. The parent sees exactly `n` stale reads
before returning. The child reads timestamp one forever afterwards. -/
theorem arbitrary_delay (h : root ≠ a) (n : ℕ) :
    ∃ (p : Trace root PUnit) (f : ℕ → Option ℕ),
      p.fair .strong ∧ Signalled p x ∧ Samples p Thr.main x f ∧ Propagates p x f ∧
      (∀ k, k ≤ n → p.state k = afterWrite root a x 1 ∧ p.pick k = Thr.main) ∧
      (∀ k, k < n → f k = some 0) ∧ f n = some 1 ∧
      (∀ k, n < k → (p.state k).pool.tree Thr.main = some (Tree.ret PUnit.unit) ∧
        p.pick k = .inl a ∧ Sample root (p.state k) (.inl a) x 1 (p.state (k + 1))) :=
  Proofs.arbitrary_delay h n

/-- The initial forked program admits a fair infinite execution with exactly
`n` stale parent reads after publication, for every natural `n`. -/
theorem flag_delay (root x : A) (n : ℕ) :
    ∃ (p : Trace root PUnit) (f : ℕ → Option ℕ), p.state 0 = startFlag root x ∧
      p.fair .strong ∧ Samples p Thr.main x f ∧ Propagates p x f ∧
      (∀ k, k < n → f (k + 2) = some 0) ∧ f (n + 2) = some 1 ∧
      (p.state (n + 3)).pool.tree Thr.main = some (Tree.ret PUnit.unit) :=
  Proofs.flag_delay root x n

end
end SSA.FairPools.Polling
