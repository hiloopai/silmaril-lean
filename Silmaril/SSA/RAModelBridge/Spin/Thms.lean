module

public import Silmaril.SSA.RAModelBridge.Spin.Defs
import Silmaril.Proofs.SSA.RAModelBridge.Spin.Store
import Silmaril.Proofs.SSA.RAModelBridge.Spin.Examples

public section

/-!
# Memory-resident CAS loops and Neel Krishnaswami's lock table

See the [bridge guide](../../../../docs/ssa/guides/ssa-ra-model-bridge.md)
for the private word layout, failure ordering and fairness assumptions.
-/

namespace SSA.RAModelBridge.Spin
open Nom SepAlg Ref
open scoped Pointwise ProdAlg
noncomputable section

/-! ## Word operations and the upstream release/acquire machine -/

section
open RA
variable {A : Type} [DecidableEq A] {w : Word A} {T P : View A}
  {V : View (Option A)} {H : Hist (Option A) Bool} {n : ℕ} {b : Bool}

/-- Every superseded free message has an occupied successor, even with gaps after held messages. -/
theorem free_latest (h : (w.hist P).msg n = some (false, V))
    (hn : (w.hist P).msg (n + 1) = none) : n = w.past.tick :=
  Proofs.free_latest h hn

/-- A successful CAS always takes the latest publication and adds a held message. -/
theorem probe_true_iff :
    w.Probe P T true V H ↔ w.state = .free ∧
      V = lift (T ⊔ P) (w.past.tick + 1) ∧ H = (w.hit P (T ⊔ P)).hist P :=
  Proofs.probe_true_iff

/-- Failure can read an older held message. Its scratch view absorbs that message. -/
theorem probe_false_iff :
    w.Probe P T false V H ↔ H = w.hist P ∧
      ∃ n W, (w.hist P).msg n = some (true, W) ∧ V = lift T 0 ⊔ W :=
  Proofs.probe_false_iff

theorem put_iff : w.Put P T V H ↔ w.state = .held ∧
    ∃ k, V = lift T (w.past.tick + 1 + k) ∧ H = (w.post P k).hist T :=
  Proofs.put_iff

theorem probe_held (hw : w.state = .held) : ∃ V, w.Probe P T false V (w.hist P) :=
  Proofs.probe_held hw

theorem probe_exists (w : Word A) (P T : RA.View A) : ∃ b V H, w.Probe P T b V H :=
  Proofs.probe_exists w P T

theorem word_wf (q : A) (hn : n = 0 ∨ n = w.past.tick) :
    WF (wordStore q (lift T n) (w.hist P)) :=
  Proofs.word_wf q hn

variable [Infinite A]

theorem probe_machine (q : A) :
    w.Probe P T b V H ↔ (raMachine (Option A) Bool).ActStep ⟨.cas, (some q, none, false, true)⟩
      (wordStore q (lift T 0) (w.hist P)) ∅ b (wordStore q V H) :=
  Proofs.probe_machine q

theorem put_machine (q : A) :
    w.Put P T V H ↔ w.state = .held ∧
      (raMachine (Option A) Bool).ActStep ⟨.write, (some q, none, false)⟩
        (wordStore q (lift T w.past.tick) (w.hist P)) ∅ () (wordStore q V H) :=
  Proofs.put_machine q

end

/-! ## Simulation and finite observations -/

section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : State A X} {b : Config A X} {B : Finset A}
  {g : Heap A} {Q : Set (X × Heap A)}

theorem decode_encode (a : Config A X) : (encode a).decode = a :=
  Proofs.decode_encode a

theorem advance_project (h : Advance root c B d) : RAModelBridge.Step root c.decode B d.decode :=
  Proofs.advance_project h

theorem advance_realize (h : RAModelBridge.Step root c.decode B b) :
    ∃ d, Advance root c B d ∧ d.decode = b :=
  Proofs.advance_realize h

theorem run_project (h : Run root c B d) : RAModelBridge.Run root c.decode B d.decode :=
  Proofs.run_project h

/-- Both directions preserve the bound names and the exact decoded endpoint. -/
theorem run_iff : (∃ d, Run root c B d ∧ d.decode = b) ↔ RAModelBridge.Run root c.decode B b :=
  Proofs.run_iff

theorem exits_iff {x : X} :
    (∃ d, Exits root c B x d ∧ d.decode = b) ↔ RAModelBridge.Exits root c.decode B x b :=
  Proofs.exits_iff

theorem fault_iff : Fault root c ↔ RAModelBridge.Fault root c.decode :=
  Proofs.fault_iff

/-- Reachable faults agree for arbitrary thread trees, even without a safety certificate. -/
theorem faults_iff : Faults root c ↔ RAModelBridge.Faults root c.decode :=
  Proofs.faults_iff

theorem standard_exits (hc : Certified root c.decode) (o : Res A (X × Heap A)) :
    (∃ B x d, Exits root c B x d ∧ o = Res.mk B (x, d.mem.heap)) ↔
      (Std.model A).Mt.withSched.ExitsTo (SSA.run c.pool) c.mem.heap o :=
  Proofs.standard_exits hc o

theorem standard_faults (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) :
    Faults root c ↔ (Std.model A).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap :=
  Proofs.standard_faults hw hc

theorem correct (ht : Correct root c.decode g Q) :
    ¬ Faults root c ∧ ∀ B x d, Exits root c B x d → ∃ B₁ x₁ h' w₁,
      Res.mk B (x, d.mem.heap) = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧
        Avoids B₁ Q ∧ Join h' g w₁ ∧ (x₁, h') ∈ Q :=
  Proofs.correct ht

theorem completion (ht : Total root c.decode g Q) (hr : Run root c B d) :
    ∃ B' x e, Exits root d B' x e :=
  Proofs.completion ht hr

/-! ## Spinning and fairness -/

theorem spin_diverges (hr : Run root c B d) (hf : Retry root d) : Diverges root c :=
  Proofs.spin_diverges hr hf

theorem diverges_realize (hd : RAModelBridge.Diverges root c.decode) : Diverges root c :=
  Proofs.diverges_realize hd

/-- Without fairness, even one reachable failed probe can be repeated forever. -/
theorem diverges_iff :
    Diverges root c ↔ RAModelBridge.Diverges root c.decode ∨ ∃ B d, Run root c B d ∧ Retry root d :=
  Proofs.diverges_iff

variable {p : ℕ → State A X} {L : ℕ → Finset A}

theorem progress_diverges (hs : ∀ n, Step root (p n) (L n) (p (n + 1)))
    (ha : ∀ n, ∃ k, n ≤ k ∧ Advance root (p k) (L k) (p (k + 1))) :
    RAModelBridge.Diverges root (p 0).decode :=
  Proofs.progress_diverges hs ha

theorem eventually_retries (hf : ¬ RAModelBridge.Diverges root (p 0).decode)
    (hs : ∀ n, Step root (p n) (L n) (p (n + 1))) :
    ∃ n, Retry root (p n) ∧ ∀ k, p (n + k) = p n ∧ L (n + k) = ∅ ∧
      ¬ Advance root (p (n + k)) (L (n + k)) (p (n + k + 1)) :=
  Proofs.eventually_retries hf hs

/-- Weak fairness for advancing turns involves both scheduling and message selection. -/
theorem no_fair_path (ht : Total root (p 0).decode g Q)
    (hs : ∀ n, Step root (p n) (L n) (p (n + 1)))
    (fair : ∀ n, (∀ k, ∃ B d, Advance root (p (n + k)) B d) →
      ∃ k, Advance root (p (n + k)) (L (n + k)) (p (n + k + 1))) : False :=
  Proofs.no_fair_path ht hs fair

end

/-! ## Examples -/

variable {A : Type} [DecidableEq A] [Infinite A]

theorem lock_program (root : A) (g : Heap A) :
    let c := encode (start root (Std.prog2.den PUnit.unit) g)
    ¬ Faults root c ∧ ∀ B d, Run root c B d → ∃ B' x e, Exits root d B' x e :=
  Proofs.lock_program root g

theorem freed_cell_fault (root x : A) (v : Val A) :
    Faults root (encode (start root ((useAfterFree (A := A)).den (PUnit.unit, x)) (Heap.single x v))) :=
  Proofs.freed_cell_fault root x v

/-- The same free lock permits immediate completion and an infinite sequence of stale misses. -/
theorem poll_diverges (root ℓ : A) :
    let c := poll root ℓ
    (∃ d, Advance root c ∅ d ∧ d.pool.Done PUnit.unit) ∧ Retry root c ∧
      Diverges root c ∧ ¬ RAModelBridge.Diverges root c.decode :=
  Proofs.poll_diverges root ℓ

end
end SSA.RAModelBridge.Spin
