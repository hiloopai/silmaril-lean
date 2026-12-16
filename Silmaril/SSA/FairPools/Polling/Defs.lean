module

public import Silmaril.SSA.FairPools.Spin.Thms

/-!
# Data polling in Neel Krishnaswami's release/acquire memory

New trace semantics for stage 9 of *ssa-v2*, fork plan §§4.1–4.2.
A committed data read joins the observed view. A failed lock probe
only updates a discarded scratch view.
-/

@[expose] public section

namespace SSA.FairPools.Polling
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root : A}

abbrev load (x : A) : (thrSig A (RAModelBridge.Sig A)).Act :=
  ⟨.inl (.inl Std.SEOp.read), x⟩

open Classical in
/-- Read the flag until it is one. -/
def loop (x : A) : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit :=
  Tree.dagger (fun _ : PUnit => Tree.node (load x) fun (b : Val A) =>
    Tree.ret (if b = (Val.num 1 : Val A) then .inl PUnit.unit else .inr PUnit.unit)) PUnit.unit

/-- A timestamp witnessing the original data read, with its exact
resulting memory and continuation. -/
def Sample (root : A) (c : State A X) (i : Thr A) (x : A) (r : ℕ) (d : State A X) : Prop :=
  ∃ κ b U, c.pool.tree i = some (Tree.node (load x) κ) ∧
    x ∈ c.mem.heap.dom ∧ (c.mem.view (.inl (Pool.tid root i))).ts x ≤ r ∧
    (c.mem.log x).msg r = some (b, U) ∧
    d = snap (c.pool.setTree i (κ b)) c.words
      (c.mem.install (.inl (Pool.tid root i)) (c.mem.view (.inl (Pool.tid root i)) ⊔ U)) c.known

/-- Record exactly the selected reads of this live address by this id. -/
def Samples (p : Trace root X) (i : Thr A) (x : A) (obs : ℕ → Option ℕ) : Prop :=
  ∀ k, match obs k with
  | none => ¬ (p.pick k = i ∧ ∃ κ, (p.state k).pool.tree i = some (Tree.node (load x) κ))
  | some r => p.pick k = i ∧ Sample root (p.state k) i x r (p.state (k + 1))

/-- Each recorded data read takes the newest message. -/
def Latest (p : Trace root X) (x : A) (obs : ℕ → Option ℕ) : Prop :=
  ∀ k r, obs k = some r → r = (p.state k).mem.clock.ts x

/-- Stale reads below a persistent timestamp occur only finitely often.
No scheduling or silent memory step is required by this predicate. -/
def Propagates (p : Trace root X) (x : A) (obs : ℕ → Option ℕ) : Prop :=
  ∀ b, (∃ t, ∀ k, t ≤ k → x ∈ (p.state k).mem.heap.dom ∧ b ≤ (p.state k).mem.clock.ts x) →
    ∃ t, ∀ k r, t ≤ k → obs k = some r → b ≤ r

/-- On a suffix the address stays live, the clock has reached b and
every message at or above b signals one. -/
def Signalled (p : Trace root X) (x : A) : Prop :=
  ∃ b t, ∀ k, t ≤ k → x ∈ (p.state k).mem.heap.dom ∧ b ≤ (p.state k).mem.clock.ts x ∧
    ∀ r v U, b ≤ r → ((p.state k).mem.log x).msg r = some (v, U) → v = .num 1

/-- Keep the child active by repeatedly reading the flag and ignoring its value. -/
def background (x : A) : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit :=
  Tree.dagger (fun _ : PUnit =>
    Tree.node (load x) fun _ => Tree.ret (.inr PUnit.unit)) PUnit.unit

/-- The parent polls. The fresh child publishes one and keeps running. -/
def flag (x : A) : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit :=
  Tree.node ⟨.inr .fork, PUnit.unit⟩ (Sum.elim (fun _ => loop x) (fun _ =>
    Tree.node ⟨.inl (.inl Std.SEOp.write), (x, Val.num 1)⟩ fun _ => background x))

/-- Start with one live cell and no children or locks. -/
def startFlag (root x : A) : State A PUnit :=
  snap (St.init (flag x)) FMap.empty (Memory.initial (Heap.single x (.num 0))) {root, x}

/-- The state immediately after the child writes one at timestamp `b`. -/
def afterWrite (root writer x : A) (b : ℕ) : State A PUnit :=
  snap ((St.init (loop x)).addThr writer (background x)) FMap.empty
    ((Memory.initial (Heap.single x (.num 0))).write writer x (.num 1) b) ({root, x} ∪ {writer})

end
end SSA.FairPools.Polling
