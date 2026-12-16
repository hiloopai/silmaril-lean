module

public import Silmaril.SSA.FairPools.Thms
public import Silmaril.SSA.RAModelBridge.Spin.Thms

/-!
# Observing threads and message choices in Neel Krishnaswami's lock model

New definitions for stage 9 of *ssa-v2*, fork plan §§4, 7.
-/

@[expose] public section

namespace SSA.FairPools.Spin
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- Record the id in the constructor of a Stage 8 turn. An unlabelled
transition may have several such witnesses with the same endpoints. -/
inductive By {root : A} {ws : FMap A (Word A)} {s : Scheduler A X} {m : Memory A}
    (i : Thr A) : {B : Finset A} → {s' : Scheduler A X} → {m' : Memory A} →
    {ws' : FMap A (Word A)} → Turn root ws s m B s' m' ws' → Prop
  | base {k v κ B b m'} (ht ha hd) :
      By i (.base (i := i) (k := k) (v := v) (κ := κ) (B := B) (b := b) (m' := m') ht ha hd)
  | fork {κ a} (ht hd hf) : By i (.fork (i := i) (κ := κ) (a := a) ht hd hf)
  | join {a κ} (ht hr) : By i (.join (i := i) (κ := κ) (a := a) ht hr)
  | detach {a κ} (ht hr) : By i (.detach (i := i) (κ := κ) (a := a) ht hr)
  | newlock {κ ℓ} (ht hd hf) : By i (.newlock (i := i) (κ := κ) (ℓ := ℓ) ht hd hf)
  | acquire {ℓ κ w U} (ht hw hp) : By i (.acquire (i := i) (κ := κ) (ℓ := ℓ) (w := w) (U := U) ht hw hp)
  | release {ℓ κ w k} (ht hw hp) : By i (.release (i := i) (κ := κ) (ℓ := ℓ) (w := w) (k := k) ht hw hp)
  | destroy {ℓ κ w} (ht hw hf) : By i (.destroy (i := i) (κ := κ) (ℓ := ℓ) (w := w) ht hw hf)

/-- A turn of the given thread including the exact fresh names. -/
def Takes (root : A) (c : State A X) (i : Thr A) (B : Finset A) (d : State A X) : Prop :=
  ∃ s m ws, ∃ h : Turn root c.words c.pool c.mem B s m ws,
    By i h ∧ Disjoint B c.known ∧ d = snap s ws m (c.known ∪ B)

/-- The witness for a failed CAS from `probe_false_iff`, including the
timestamp of the held message. Its scratch view is discarded. -/
def Miss (c : State A X) (i : Thr A) (ℓ : A) (r : ℕ) : Prop :=
  ∃ κ w V, c.pool.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) ∧
    c.words.val ℓ = some w ∧ (w.hist (c.mem.view (.inr ℓ))).msg r = some (true, V)

/-- A spinner is schedulable even when the abstract acquire is blocked. -/
def Eligible (root : A) (c : State A X) (i : Thr A) : Prop :=
  (∃ B d, Takes root c i B d) ∨ ∃ ℓ r, Miss c i ℓ r

/-- `none` labels an advancing turn. A failed CAS records its word and
the observed timestamp, allocates nothing and leaves the state unchanged. -/
def Tick (root : A) (c : State A X) (i : Thr A) (B : Finset A) (d : State A X) :
    Option (A × ℕ) → Prop
  | none => Takes root c i B d
  | some (ℓ, r) => B = ∅ ∧ d = c ∧ Miss c i ℓ r

/-- An infinite execution with observable choices. -/
structure Trace (root : A) (X : Type) [Nominal A X] where
  state : ℕ → State A X
  pick : ℕ → Thr A
  names : ℕ → Finset A
  miss : ℕ → Option (A × ℕ)
  tick : ∀ k, Tick root (state k) (pick k) (names k) (state (k+1)) (miss k)

variable {root : A}

def Trace.fair (p : Trace root X) (m : Mode) : Prop :=
  m.fair (fun k => Eligible root (p.state k)) p.pick

/-- If the word stays at or above a timestamp, a thread can only
observe smaller timestamps finitely often. Successful probes already
take the newest message. No silent propagation step is needed. -/
def Trace.propagates (p : Trace root X) : Prop :=
  ∀ i ℓ b, (∃ t, ∀ k, t ≤ k → ∃ w, (p.state k).words.val ℓ = some w ∧ b ≤ w.past.tick) →
    ∃ t, ∀ k r, t ≤ k → p.pick k = i → p.miss k = some (ℓ,r) → b ≤ r

/-- The stronger policy of always probing the newest message. -/
def Trace.latest (p : Trace root X) : Prop :=
  ∀ k ℓ r w, p.miss k = some (ℓ,r) → (p.state k).words.val ℓ = some w → r = w.past.tick

/-- An acquire can spin, but the abstract pool has no advancing turn. -/
def BlockedSpin (root : A) (c : State A X) : Prop :=
  Retry root c ∧ ¬ ∃ B d, Advance root c B d

/-- Every reachable pool with a spinner has an abstract move. Some
other thread, for example the holder, may have to make that move. -/
def Unblocked (root : A) (c : State A X) : Prop :=
  ∀ B d, RAModelBridge.Spin.Run root c B d → ¬ BlockedSpin root d

/-- Divergence allowing bottom within a turn and imposing independent
thread and memory constraints on infinite schedules. -/
def FairDiverges (root : A) (m : Mode) (c : State A X) : Prop :=
  (∃ B d i, RAModelBridge.Spin.Run root c B d ∧ d.pool.tree i = some ⊥) ∨
    ∃ p : Trace root X, p.state 0 = c ∧ p.fair m ∧ p.propagates

/-- A pending lock acquisition. -/
def Waiting (c : State A X) (i : Thr A) (ℓ : A) : Prop :=
  ∃ κ, c.pool.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ)

/-- The advancing turn of a pending acquire. -/
def Trace.wins (p : Trace root X) (i : Thr A) (ℓ : A) (k : ℕ) : Prop :=
  Waiting (p.state k) i ℓ ∧ p.pick k = i ∧ p.miss k = none

/-- The main thread requests a held lock. The optional child releases
it in one turn. With no child the abstract pool is blocked. -/
def heldPool (root ℓ : A) (child : Option A) : State A PUnit :=
  let take : (thrSig A (RAModelBridge.Sig A)).Act := ⟨.inr .acquire, ℓ⟩
  let give : (thrSig A (RAModelBridge.Sig A)).Act := ⟨.inr .release, ℓ⟩
  let s := St.init (Tree.op take)
  snap (child.elim s (fun a => s.addThr a (Tree.op give)))
    (FMap.single ℓ (Word.fresh.hit .zero .zero)) (Memory.initial Heap.empty)
    (child.elim {root, ℓ} (fun a => {root, ℓ, a}))

/-- The newest word is free. -/
def OpenAt (c : State A X) (ℓ : A) : Prop :=
  ∃ w, c.words.val ℓ = some w ∧ w.state = .free

open Classical in
/-- Give each id separate deadlines when it can advance and
when it can only retry. -/
def tag (root : A) (c : State A X) (i : Thr A) : Thr A × Bool :=
  (i, decide (∃ B d, Takes root c i B d))

open Classical in
def offers (root : A) (c : State A X) : Finset (Thr A × Bool) :=
  (c.pool.threads.filter (Eligible root c)).image (tag root c)

/-- Retain deadlines across gaps in the eligibility of either tag. -/
def Trace.tagged (p : Trace root X) : Prop :=
  Scheduled .strong (fun k => offers root (p.state k)) (fun k => tag root (p.state k) (p.pick k))

/-- One infinite contender. Each iteration releases and retakes the lock. -/
def contender (ℓ : A) : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit :=
  Tree.dagger (fun _ : PUnit =>
    Tree.node ⟨.inr .release, ℓ⟩ fun _ =>
      Tree.node ⟨.inr .acquire, ℓ⟩ fun _ => Tree.ret (.inr PUnit.unit)) PUnit.unit

/-- The owner starts with the lock. The child wants it once. -/
def contest (root ℓ a : A) : State A PUnit :=
  let take : (thrSig A (RAModelBridge.Sig A)).Act := ⟨.inr .acquire, ℓ⟩
  snap ((St.init (contender ℓ)).addThr a (Tree.op take))
    (FMap.single ℓ (Word.fresh.hit .zero .zero)) (Memory.initial Heap.empty) {root, ℓ, a}

/-- Permanent waiting despite infinitely many opportunities and
infinitely many successful acquisitions by the main thread. -/
def Trace.starves (p : Trace root PUnit) (ℓ a : A) : Prop :=
  (∀ k, Waiting (p.state k) (Sum.inl a) ℓ ∧ ¬ p.wins (Sum.inl a) ℓ k) ∧
    Often (fun k => OpenAt (p.state k) ℓ ∧ p.wins Thr.main ℓ k)

/-- Closed source program. Allocate a lock, take it and fork.
The parent releases and reacquires forever. The child waits once. -/
def race : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit :=
  Tree.node ⟨.inr .newlock, PUnit.unit⟩ fun ℓ =>
    Tree.node ⟨.inr .acquire, ℓ⟩ fun _ =>
      Tree.node ⟨.inr .fork, PUnit.unit⟩
        (Sum.elim (fun _ => contender ℓ) (fun _ => Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSig A (RAModelBridge.Sig A)).Act)))

/-- No preallocated lock, child thread or message. -/
def startRace (root : A) : State A PUnit :=
  snap (St.init race) FMap.empty (Memory.initial Heap.empty) {root}

end
end SSA.FairPools.Spin
