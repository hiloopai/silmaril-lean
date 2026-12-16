module

public import Silmaril.SSA.RAModelBridge.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms

@[expose] public section

/-!
# Memory-resident spin locks for Neel Krishnaswami's concurrent SSA

A lock has its own private RA history. A successful CAS commits the
acquired view. A failed probe drops its scratch view and leaves the
acquire node pending. Release is a checked, timestamp-increasing write.
-/

namespace SSA.RAModelBridge.Spin
open Nom
open scoped Pointwise
noncomputable section
variable {A X : Type} [DecidableEq A]

/-- The local address `none` denotes the lock word. Data retain their own
coordinates `some x`. Each lock uses a separate instance of this address space. -/
def lift (V : RA.View A) (n : ℕ) : RA.View (Option A) where
  ts x := x.elim n V.ts
  fin := by
    obtain ⟨s, hs⟩ := V.fin
    exact ⟨insert none (s.image some), fun x h => by
      cases x with
      | none => exact Finset.mem_insert_self _ _
      | some a => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hs a h))⟩

/-- Preceding messages. The successor of a free message is occupied by
a successful CAS. Release writes can leave gaps after held messages. -/
inductive Past (A : Type)
  | empty
  | free (older : Past A) (payload : RA.View A)
  | held (older : Past A) (payload : RA.View A) (gap : ℕ)

def Past.tick : Past A → ℕ
  | .empty => 0
  | .free p _ => p.tick + 1
  | .held p _ k => p.tick + 1 + k

def Past.log : Past A → RA.Hist (Option A) Bool
  | .empty => .empty
  | .free p V => p.log.add p.tick (false, lift V p.tick)
  | .held p V _ => p.log.add p.tick (true, lift V p.tick)

/-- The newest message plus its predecessors. A free message uses the
publication in the memory's lock coordinate. A held message remembers
the winning CAS view. -/
structure Word (A : Type) where
  past : Past A
  winner : Option (RA.View A)

namespace Word

def fresh : Word A := ⟨.empty, none⟩

def state (w : Word A) : LockSt := if w.winner.isSome then .held else .free

def hist (w : Word A) (P : RA.View A) : RA.Hist (Option A) Bool :=
  w.past.log.add w.past.tick (w.winner.isSome, lift (w.winner.getD P) w.past.tick)

def hit (w : Word A) (P U : RA.View A) : Word A :=
  ⟨.free w.past P, some U⟩

def post (w : Word A) (P : RA.View A) (gap : ℕ) : Word A :=
  ⟨.held w.past (w.winner.getD P) gap, none⟩

/-- A probe starts with the thread's data view and clock zero for this
private word. The actual upstream CAS determines its result. -/
def Probe (w : Word A) (P T : RA.View A) (b : Bool)
    (V : RA.View (Option A)) (H : RA.Hist (Option A) Bool) : Prop :=
  RA.casF none false true (.view (lift T 0)) (.hist (w.hist P)) b (.view V) (some (.hist H))

/-- Checked release. The writer is current on the word itself. -/
def Put (w : Word A) (P T : RA.View A) (V : RA.View (Option A))
    (H : RA.Hist (Option A) Bool) : Prop :=
  w.winner.isSome = true ∧
    RA.writeF none false (.view (lift T w.past.tick)) (.hist (w.hist P)) () (.view V) (some (.hist H))

end Word

/-- A two-cell store for an individual word operation. -/
def wordStore (q : A) (V : RA.View (Option A)) (H : RA.Hist (Option A) Bool) : RA.Store (Option A) Bool :=
  (RA.Store.empty.put none (some (.hist H))).put (some q) (some (.view V))

variable [Infinite A] [Nominal A X]

/-- Only thread trees and modes, memory (including the private synchronization
locations), and reserved names are stored. There is no scheduler lock table. -/
structure State (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] where
  main : FsTree A (thrSig A (Sig A)) X
  thr : FMap A (FsTree A (thrSig A (Sig A)) X × ThrMode)
  words : FMap A (Word A)
  mem : Memory A
  known : Finset A

/-- Read back the lock states from the newest bits. This projection also lets us
reuse the source scheduler's nominal freshness and thread control operations. -/
def State.pool (c : State A X) : Scheduler A X :=
  St.mk c.main c.thr (c.words.mapVal Word.state)

def State.decode (c : State A X) : Config A X := ⟨c.pool, c.mem, c.known⟩

/-- Retain the thread fields of the given scheduler. -/
def snap (s : Scheduler A X) (ws : FMap A (Word A)) (m : Memory A) (K : Finset A) : State A X :=
  ⟨s.main, s.thr, ws, m, K⟩

def Word.ofState : LockSt → Word A
  | .free => .fresh
  | .held => ⟨.empty, some .zero⟩

/-- Initialize synchronization locations for a pool. The usual initial pool
has no locks. -/
def encode (c : Config A X) : State A X :=
  snap c.pool (c.pool.lk.mapVal Word.ofState) c.mem c.known

/-- A turn that advances a thread. The scheduler argument gives its trees and
the names to avoid. Only the word operations test and change the lock bits.
The non-lock rules follow Krishnaswami's `Machine.PoolStep`. -/
inductive Turn (root : A) (ws : FMap A (Word A)) (s : Scheduler A X) (m : Memory A) :
    Finset A → Scheduler A X → Memory A → FMap A (Word A) → Prop
  | base {i k v κ B b m'} :
      s.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → Access m (Pool.tid root i) ⟨k, v⟩ B b m' →
      Disjoint B (supp s) → Turn root ws s m B (s.setTree i (κ b)) m' ws
  | fork {i κ a} :
      s.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) → a ∉ supp s → a ∉ supp m.heap →
      Turn root ws s m {a} ((s.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit)))
        (m.publish (Pool.tid root i) (.inl a)) ws
  | join {i} {a : A} {κ} :
      s.tree i = some (Tree.node ⟨.inr .join, a⟩ κ) → s.JoinReady a →
      Turn root ws s m ∅ ((s.setTree i (κ PUnit.unit)).dropThr a)
        (m.collect (Pool.tid root i) (.inl a)) ws
  | detach {i} {a : A} {κ} :
      s.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ) → s.Joinable a →
      Turn root ws s m ∅ ((s.setTree i (κ PUnit.unit)).detach a) m ws
  | newlock {i κ ℓ} :
      s.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) → ℓ ∉ supp s → ℓ ∉ supp m.heap →
      Turn root ws s m {ℓ} (s.setTree i (κ ℓ))
        (m.publish (Pool.tid root i) (.inr ℓ)) (ws.insert ℓ .fresh)
  | acquire {i} {ℓ : A} {κ w U} :
      s.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) → ws.val ℓ = some w →
      w.Probe (m.view (.inr ℓ)) (m.view (.inl (Pool.tid root i))) true
        (lift U (w.past.tick + 1)) ((w.hit (m.view (.inr ℓ)) U).hist (m.view (.inr ℓ))) →
      Turn root ws s m ∅ (s.setTree i (κ PUnit.unit))
        (m.install (.inl (Pool.tid root i)) U) (ws.insert ℓ (w.hit (m.view (.inr ℓ)) U))
  | release {i} {ℓ : A} {κ w k} :
      s.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ) → ws.val ℓ = some w →
      w.Put (m.view (.inr ℓ)) (m.view (.inl (Pool.tid root i)))
        (lift (m.view (.inl (Pool.tid root i))) (w.past.tick + 1 + k))
        ((w.post (m.view (.inr ℓ)) k).hist (m.view (.inl (Pool.tid root i)))) →
      Turn root ws s m ∅ (s.setTree i (κ PUnit.unit))
        (m.publish (Pool.tid root i) (.inr ℓ)) (ws.insert ℓ (w.post (m.view (.inr ℓ)) k))
  | destroy {i} {ℓ : A} {κ w} :
      s.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ) → ws.val ℓ = some w → w.winner = none →
      Turn root ws s m ∅ (s.setTree i (κ PUnit.unit)) (m.collect (Pool.tid root i) (.inr ℓ)) (ws.erase ℓ)

/-- An actual failed CAS on a pending acquire. The scratch view is discarded.
The thread is immediately eligible to try again. -/
def Retry (root : A) (c : State A X) : Prop :=
  ∃ (i : Thr A) (ℓ : A), ∃ κ w V, c.pool.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) ∧
    c.words.val ℓ = some w ∧ w.Probe (c.mem.view (.inr ℓ)) (c.mem.view (.inl (Pool.tid root i)))
      false V (w.hist (c.mem.view (.inr ℓ)))

def Advance (root : A) (c : State A X) (B : Finset A) (d : State A X) : Prop :=
  ∃ s m ws, Turn root c.words c.pool c.mem B s m ws ∧
    Disjoint B c.known ∧ d = snap s ws m (c.known ∪ B)

def Step (root : A) (c : State A X) (B : Finset A) (d : State A X) : Prop :=
  Advance root c B d ∨ (B = ∅ ∧ d = c ∧ Retry root c)

abbrev Run (root : A) := Machine.Chain (Step (X := X) root)

def Exits (root : A) (c : State A X) (B : Finset A) (x : X) (d : State A X) : Prop :=
  Run root c B d ∧ d.pool.Done x

/-- Faults use the source thread checks. Lock operations fault when their
memory operation has no result. A failed CAS is a result. -/
inductive Fault (root : A) (c : State A X) : Prop
  | base {i k v κ} : c.pool.tree i = some (Tree.node ⟨.inl k, v⟩ κ) →
      (Std.model A).Mt.step ⟨k, v⟩ c.mem.heap = none → Fault root c
  | read {i x κ} : c.pool.tree i = some (Tree.node ⟨.inl (.inl Std.SEOp.read), x⟩ κ) →
      (∀ n, (c.mem.view (.inl (Pool.tid root i))).ts x ≤ n → (c.mem.log x).msg n = none) → Fault root c
  | join {i} {a : A} {κ} : c.pool.tree i = some (Tree.node ⟨.inr .join, a⟩ κ) →
      ¬ c.pool.Joinable a → Fault root c
  | detach {i} {a : A} {κ} : c.pool.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ) →
      ¬ c.pool.Joinable a → Fault root c
  | acquire {i} {ℓ : A} {κ} : c.pool.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) →
      (¬ ∃ w b V H, c.words.val ℓ = some w ∧
        w.Probe (c.mem.view (.inr ℓ)) (c.mem.view (.inl (Pool.tid root i))) b V H) → Fault root c
  | release {i} {ℓ : A} {κ} : c.pool.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ) →
      (¬ ∃ w V H, c.words.val ℓ = some w ∧
        w.Put (c.mem.view (.inr ℓ)) (c.mem.view (.inl (Pool.tid root i))) V H) → Fault root c
  | destroy {i} {ℓ : A} {κ} : c.pool.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ) →
      (¬ ∃ w, c.words.val ℓ = some w ∧ w.winner = none) → Fault root c

def Faults (root : A) (c : State A X) : Prop :=
  ∃ B d, Run root c B d ∧ Fault root d

def Diverges (root : A) (c : State A X) : Prop :=
  ∃ I : State A X → Prop, I c ∧ ∀ d, I d →
    (∃ i, d.pool.tree i = some ⊥) ∨ ∃ B e, Step root d B e ∧ I e

/-- A single acquire after an uncontended acquisition and release. The
lock has messages free (0), held (1), free (2), with zero data views. -/
def poll (root ℓ : A) : State A PUnit :=
  let a : (thrSig A (Sig A)).Act := ⟨.inr .acquire, ℓ⟩
  let w := (Word.fresh.hit .zero .zero).post .zero 0
  snap (St.init (Tree.op a)) (FMap.single ℓ w) (Memory.initial Heap.empty) {root, ℓ}

end
end SSA.RAModelBridge.Spin
