module

public import Silmaril.SSA.Krishnaswami.Model.RALock.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Thms

@[expose] public section

/-!
# Release/acquire execution of Neel Krishnaswami's concurrent SSA

The terms, continuations, checks, histories and views are Krishnaswami's.
The scheduler-indexed memory, deallocation and visibility invariant are new.
See [the bridge guide](../../../docs/ssa/guides/ssa-ra-model-bridge.md).
-/

namespace SSA.RAModelBridge

open Nom SepAlg
open scoped Pointwise ProdAlg
noncomputable section

variable {A X : Type} [DecidableEq A] [Infinite A]

/-- Left for a thread (including stopped children), right for a lock. -/
abbrev Owner (A : Type) := A ⊕ A

/-- Only histories in the domain of `heap` are live. The clock caches the greatest
timestamp, even on a retired history. Unused coordinates start at zero. -/
structure Memory (A : Type) where
  heap : Heap A
  log : A → RA.Hist A (Val A)
  clock : RA.View A
  view : Owner A → RA.View A

namespace Memory

/-- Embed a heap with one message per live address and zero views. -/
def initial (w : Heap A) : Memory A :=
  ⟨w, fun x => RA.Hist.empty.add 0 ((w.val x).getD (.num 0), .zero), .zero, fun _ => .zero⟩

def fits (m : Memory A) (V : RA.View A) : Prop :=
  ∀ x, (m.log x).msg (V.ts x) ≠ none

/-- A consistent cache and actual message timestamps for all views. -/
structure WF (m : Memory A) : Prop where
  last : ∀ x, (m.log x).Last (m.clock.ts x)
  value : ∀ x v, m.heap.val x = some v → ∃ U, (m.log x).msg (m.clock.ts x) = some (v, U)
  owner : ∀ o, m.fits (m.view o)
  message : ∀ x t v U, (m.log x).msg t = some (v, U) → m.fits U

def install (m : Memory A) (o : Owner A) (V : RA.View A) : Memory A :=
  { m with view := Function.update m.view o V }

def publish (m : Memory A) (t : A) (o : Owner A) : Memory A :=
  m.install o (m.view (.inl t))

def collect (m : Memory A) (t : A) (o : Owner A) : Memory A :=
  m.install (.inl t) (m.view (.inl t) ⊔ m.view o)

/-- Out-of-order writes are permitted. Only a new maximum changes the heap projection. -/
def write (m : Memory A) (t x : A) (v : Val A) (n : ℕ) : Memory A :=
  let V := (m.view (.inl t)).set x n
  { heap := if m.clock.ts x < n then m.heap.set x v else m.heap
    log := Function.update m.log x ((m.log x).add n (v, V))
    clock := m.clock.set x (max (m.clock.ts x) n)
    view := Function.update m.view (.inl t) V }

def alloc (m : Memory A) (t x : A) (v : Val A) : Memory A :=
  { m with heap := m.heap.set x v
           log := Function.update m.log x (RA.Hist.empty.add 0 (v, m.view (.inl t))) }

/-- Retire the history. Old timestamps can still occur in published views. -/
def free (m : Memory A) (x : A) : Memory A := { m with heap := m.heap.erase x }

open Classical in
/-- Heap-changing logical steps establish a new common baseline. -/
def ghost (m : Memory A) (w : Heap A) : Memory A :=
  if w = m.heap then m else initial w

/-- A choice of distinct store addresses for the live view cells. Addresses
of view cells are private and need not coincide with language-level IDs. -/
structure Layout (m : Memory A) (keys : FMap A (Owner A)) : Prop where
  separate : Disjoint keys.dom m.heap.dom
  unique : ∀ {x y o}, keys.val x = some o → keys.val y = some o → x = y

/-- Reconstitute the upstream store. Unmapped views and retired histories
are absent. -/
def pack (m : Memory A) (keys : FMap A (Owner A)) : RA.Store A (Val A) where
  val x := if x ∈ m.heap.dom then some (.hist (m.log x))
    else (keys.val x).map fun o => .view (m.view o)
  fin := ⟨m.heap.dom ∪ keys.dom, fun x h => by
    by_contra hn
    simp only [Finset.mem_union, not_or] at hn
    simp [hn.1, FMap.not_mem_dom_iff.mp hn.2] at h⟩

/-- The histories of an owned heap fragment with exactly one view cell. -/
def partStore (m : Memory A) (h : Heap A) (addr : A) (o : Owner A) : RA.Store A (Val A) :=
  ({ m with heap := h } : Memory A).pack (FMap.single addr o)

end Memory

abbrev Sig (A : Type) [DecidableEq A] [Infinite A] := (Std.model A).sig
abbrev Scheduler (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] := St A (Sig A) X

/-- Actual data actions of the standard signature. Reads choose any admissible
message and writes any unused timestamp strictly above the acting view. -/
inductive Access (m : Memory A) (t : A) :
    (a : (Sig A).Act) → Finset A → (Sig A).Ret a.kind → Memory A → Prop
  | read {x n b U} : x ∈ m.heap.dom → (m.view (.inl t)).ts x ≤ n →
      (m.log x).msg n = some (b, U) →
      Access m t (Std.readA x) ∅ b (m.install (.inl t) (m.view (.inl t) ⊔ U))
  | write {x n v} : x ∈ m.heap.dom → (m.view (.inl t)).ts x < n → (m.log x).msg n = none →
      Access m t (Std.writeA x v) ∅ PUnit.unit (m.write t x v n)
  | alloc {x v} : x ∉ supp m.heap → x ∉ supp v → m.clock.ts x = 0 →
      Access m t (Std.allocA v) {x} x (m.alloc t x v)
  | free {x} : x ∈ m.heap.dom → Access m t (Std.freeA x) ∅ PUnit.unit (m.free x)
  | choice {u B b w} : (Std.model A).Mt.ActStep ⟨.inl Std.SEOp.ch, u⟩ m.heap B b w →
      Access m t ⟨.inl Std.SEOp.ch, u⟩ B b (m.ghost w)
  | logical {k v B b w} : (Std.model A).Mt.ActStep ⟨.inr k, v⟩ m.heap B b w →
      Access m t ⟨.inr k, v⟩ B b (m.ghost w)

variable [Nominal A X]

/-- One turn of the unannotated scheduler. The control clauses follow
Krishnaswami's `Machine.PoolStep`. No typing or ownership evidence is required. -/
inductive Move (root : A) : Scheduler A X → Memory A → Finset A → Scheduler A X → Memory A → Prop
  /-- an action of the model takes a step of the machine -/
  | base {σ : Scheduler A X} {i : Thr A} {k : (Sig A).Kind} {v : (Sig A).Arg k}
      {κ : (thrSig A (Sig A)).R ⟨.inl k, v⟩ → Tree (thrSig A (Sig A)).R X} {w w' : Memory A} {B : Finset A}
      {b : (Sig A).Ret k} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → Access w (Pool.tid root i) ⟨k, v⟩ B b w' →
      Disjoint B (supp σ) → Move root σ w B (σ.setTree i (κ b)) w'
  /-- `fork` adds a child with a new id -/
  | fork {σ : Scheduler A X} {i : Thr A}
      {κ : (thrSig A (Sig A)).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig A (Sig A)).R X} {w : Memory A} {a : A} :
      σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) → a ∉ supp σ → a ∉ supp w.heap →
      Move root σ w {a} ((σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit)))
        (w.publish (Pool.tid root i) (.inl a))
  /-- `join a` removes a child that is joinable and has ended -/
  | join {σ : Scheduler A X} {i : Thr A} {a : A}
      {κ : (thrSig A (Sig A)).R ⟨.inr .join, a⟩ → Tree (thrSig A (Sig A)).R X} {w : Memory A} :
      σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ) → σ.JoinReady a →
      Move root σ w ∅ ((σ.setTree i (κ PUnit.unit)).dropThr a)
        (w.collect (Pool.tid root i) (.inl a))
  /-- `detach a` detaches a child that is joinable -/
  | detach {σ : Scheduler A X} {i : Thr A} {a : A}
      {κ : (thrSig A (Sig A)).R ⟨.inr .detach, a⟩ → Tree (thrSig A (Sig A)).R X} {w : Memory A} :
      σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ) → σ.Joinable a →
      Move root σ w ∅ ((σ.setTree i (κ PUnit.unit)).detach a) w
  /-- `newlock` adds a free lock with a new name -/
  | newlock {σ : Scheduler A X} {i : Thr A}
      {κ : (thrSig A (Sig A)).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig A (Sig A)).R X} {w : Memory A} {ℓ : A} :
      σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) → ℓ ∉ supp σ → ℓ ∉ supp w.heap →
      Move root σ w {ℓ} ((σ.setTree i (κ ℓ)).setLock ℓ LockSt.free)
        (w.publish (Pool.tid root i) (.inr ℓ))
  /-- `acquire ℓ` takes a free lock -/
  | acquire {σ : Scheduler A X} {i : Thr A} {ℓ : A}
      {κ : (thrSig A (Sig A)).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig A (Sig A)).R X} {w : Memory A} :
      σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.free →
      Move root σ w ∅ ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.held)
        (w.collect (Pool.tid root i) (.inr ℓ))
  /-- `release ℓ` frees a held lock -/
  | release {σ : Scheduler A X} {i : Thr A} {ℓ : A}
      {κ : (thrSig A (Sig A)).R ⟨.inr .release, ℓ⟩ → Tree (thrSig A (Sig A)).R X} {w : Memory A} :
      σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.held →
      Move root σ w ∅ ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.free)
        (w.publish (Pool.tid root i) (.inr ℓ))
  /-- `destroy ℓ` removes a free lock -/
  | destroy {σ : Scheduler A X} {i : Thr A} {ℓ : A}
      {κ : (thrSig A (Sig A)).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig A (Sig A)).R X} {w : Memory A} :
      σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.free →
      Move root σ w ∅ ((σ.setTree i (κ PUnit.unit)).dropLock ℓ)
        (w.collect (Pool.tid root i) (.inr ℓ))

/-- Known names are reserved across the run, including after free and join. -/
structure Config (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] where
  pool : Scheduler A X
  mem : Memory A
  known : Finset A

def Step (root : A) (c : Config A X) (B : Finset A) (d : Config A X) : Prop :=
  Move root c.pool c.mem B d.pool d.mem ∧ Disjoint B c.known ∧ d.known = c.known ∪ B

abbrev Run (root : A) := Machine.Chain (Step (X := X) root)

def Exits (root : A) (c : Config A X) (B : Finset A) (x : X) (d : Config A X) : Prop :=
  Run root c B d ∧ d.pool.Done x

/-- Bad scheduler checks, bad logical steps, invalid addresses, or an unreadable history. -/
def Fault (root : A) (c : Config A X) : Prop :=
  (Std.model A).Mt.PoolFault c.pool c.mem.heap ∨
  ∃ (i : Thr A) (x : A) (κ : Val A → Tree (thrSig A (Sig A)).R X),
    c.pool.tree i = some (Tree.node ⟨.inl (.inl Std.SEOp.read), x⟩ κ) ∧
    ∀ n, (c.mem.view (.inl (Pool.tid root i))).ts x ≤ n → (c.mem.log x).msg n = none

def Faults (root : A) (c : Config A X) : Prop :=
  ∃ B d, Run root c B d ∧ Fault root d

def Diverges (root : A) (c : Config A X) : Prop :=
  ∃ I : Config A X → Prop, I c ∧ ∀ d, I d →
    (∃ i, d.pool.tree i = some ⊥) ∨ ∃ B e, Step root d B e ∧ I e

open Classical in
/-- Krishnaswami's observation convention. A fault overrides all outcomes.
Inside the set, `none` denotes divergence. Deadlock is observed separately. -/
def out (root : A) (c : Config A X) : Option (Set (Option (Res A (X × Heap A)))) :=
  if Faults root c then none
  else some {o | (∃ B x d, Exits root c B x d ∧ o = some (Res.mk B (x, d.mem.heap))) ∨
    (Diverges root c ∧ o = none)}

/-- Which data cells a memory action actually accesses. -/
def target : (Sig A).Act → Option A
  | ⟨.inl .read, x⟩ => some x
  | ⟨.inl .write, (x, _)⟩ => some x
  | ⟨.inl .free, x⟩ => some x
  | _ => none

/-- At a pending live access, the issuing thread sees the newest message. -/
def Current (root : A) (s : Scheduler A X) (m : Memory A) : Prop :=
  ∀ i k v κ x, s.tree i = some (Tree.node ⟨.inl k, v⟩ κ) →
    target ⟨k, v⟩ = some x → x ∈ m.heap.dom →
    m.clock.ts x ≤ (m.view (.inl (Pool.tid root i))).ts x

abbrev Parts (A X : Type) [DecidableEq A] [Infinite A] :=
  Pool.Cfg A (Sig A) (Heap A) (Std.Fml A) X

/-- The view responsible for a resource in Krishnaswami's pool. -/
def owner : Pool.Slot A → Option (Owner A)
  | .thr t | .ent t => some (.inl t)
  | .lock ℓ => some (.inr ℓ)
  | _ => none

def Sees (m : Memory A) (o : Owner A) (h : Heap A) : Prop :=
  ∀ x ∈ h.dom, m.clock.ts x ≤ (m.view o).ts x

/-- The heap of every running thread, stopped child and free lock is current
at that owner's view. Stopped children retain their publication until join. -/
def Visible (m : Memory A) (s : Parts A X) (g : Part A (Heap A) (Std.Fml A)) : Prop :=
  ∀ i o, owner i = some o → Sees m o (s.part g i).1

/-- A simulation invariant, witnessed by the upstream pool with parts. -/
def Certified (root : A) (c : Config A X) : Prop :=
  c.mem.WF ∧ ∃ (s : Parts A X) (g : Part A (Heap A) (Std.Fml A)) (D : Finset A),
    Pool.Rel (Std.model A).Mt (Std.thr A).sem root g D c.pool c.mem.heap s ∧
    Visible c.mem s g ∧ D ⊆ c.known ∧ Supports (↑c.known : Set A) s ∧ supp c.mem.heap ⊆ c.known

/-- Erase formulas exactly as in the upstream closed-program theorem. -/
def startAt (root : A) (c : (Std.thr A).Tr X) (m : Memory A) : Config A X :=
  ⟨St.init (Tree.forget c), m, insert root (supp m.heap)⟩

def start (root : A) (c : (Std.thr A).Tr X) (w : Heap A) : Config A X :=
  startAt root c (Memory.initial w)

/-- The framed postcondition of Krishnaswami's triple, up to renaming
bound names. Visibility and freedom from reachable faults hold for all runs. -/
structure Correct (root : A) (c : Config A X) (g : Heap A) (Q : Set (X × Heap A)) : Prop where
  certified : Certified root c
  safe : ¬ Faults root c
  post : ∀ B x d, Exits root c B x d → ∃ B₁ x₁ h' w₁,
    Res.mk B (x, d.mem.heap) = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧
    Avoids B₁ Q ∧ Join h' g w₁ ∧ (x₁, h') ∈ Q

/-- Every reachable prefix has a completion and infinite runs are excluded. -/
structure Total (root : A) (c : Config A X) (g : Heap A) (Q : Set (X × Heap A)) : Prop
    extends Correct root c g Q where
  finite : ¬ Diverges root c
  unblocked : ∀ B d, Run root c B d → ¬ (Std.model A).Mt.PoolStuck d.pool d.mem.heap
  completion : ∀ B d, Run root c B d → ∃ B' x e, Exits root d B' x e

/-- An intrinsically well-sorted region without a CSL derivation from an
owned cell. It frees its argument and immediately reads it. -/
def useAfterFree : Ref.CTm (Std.thr A) [Ty.base Std.SBase.loc] (.arr (Ty.base Std.SBase.val)) .reg :=
  .op Std.SEOp.free (.var .z)
    (.op Std.SEOp.read (.var (.s .z)) (.app .stoup (.var .z)))

end
end SSA.RAModelBridge
