module

public import Silmaril.SSA.Krishnaswami.Thread.Sig.Thms
public import Silmaril.SSA.Krishnaswami.Thread.FMap.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Elim.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Fs.Thms
public import Silmaril.SSA.Krishnaswami.Run.Rounds.Thms
public import Mathlib.Data.Finset.Sum

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/State.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The scheduler (lab-assertions-threads.md 1.2, 1.3)

* `St`: a state of the scheduler.  The tree of the main thread; a finite map from ids to the tree
  of a child, and whether it is joinable or detached; a finite map from locks to `free` or `held`.
* `Ended t`: the tree `t` is `ret x` or a `stop` node.
* `St.Enabled σ i`: the thread `i` of `σ` has not ended, and is not waiting at an `acquire` or a `join`.
* `stepNode`, `step σ i`: one step of the thread `i`, a tree over the actions of the scheduler.
* `body`, `run`: the loop.  `run σ = body†(σ)`.
* `run_done`, `run_pick`: its unfolding.
-/

@[expose] public section

universe u

namespace SSA

open Nom

/-- A child is joinable, or detached. -/
inductive ThrMode : Type
  | joinable | detached
  deriving DecidableEq

/-- A lock is free, or held. -/
inductive LockSt : Type
  | free | held
  deriving DecidableEq

instance instNominalMode (𝔸 : Type*) : Nominal 𝔸 ThrMode := Nominal.discrete 𝔸 ThrMode

instance instNominalLockSt (𝔸 : Type*) : Nominal 𝔸 LockSt := Nominal.discrete 𝔸 LockSt

section Defs

variable (𝔸 : Type u) [DecidableEq 𝔸] (S : ActSig.{u}) [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] (X : Type u) [Nominal 𝔸 X]

/-- A state of the scheduler. -/
def St : Type u :=
  FsTree 𝔸 (thrSig 𝔸 S) X × FMap 𝔸 (FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode) × FMap 𝔸 LockSt

instance St.instNominal : Nominal 𝔸 (St 𝔸 S X) :=
  inferInstanceAs
    (Nominal 𝔸 (FsTree 𝔸 (thrSig 𝔸 S) X × FMap 𝔸 (FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode) × FMap 𝔸 LockSt))

end Defs

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- The tree has ended: it is `ret x`, or a `stop` node. -/
def Ended (t : Tree (thrSig 𝔸 S).R X) : Prop :=
  (∃ x, t = Tree.ret x) ∨ ∃ κ, t = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ

namespace St

/-- The state with these three parts. -/
def mk (m : FsTree 𝔸 (thrSig 𝔸 S) X) (t : FMap 𝔸 (FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode))
    (l : FMap 𝔸 LockSt) : St 𝔸 S X := (m, t, l)

/-- The tree of the main thread. -/
def main (σ : St 𝔸 S X) : FsTree 𝔸 (thrSig 𝔸 S) X := σ.1

/-- The children. -/
def thr (σ : St 𝔸 S X) : FMap 𝔸 (FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode) := σ.2.1

/-- The locks. -/
def lk (σ : St 𝔸 S X) : FMap 𝔸 LockSt := σ.2.2

@[simp] theorem main_mk (m : FsTree 𝔸 (thrSig 𝔸 S) X) (t l) : (mk m t l).main = m := rfl

@[simp] theorem thr_mk (m : FsTree 𝔸 (thrSig 𝔸 S) X) (t l) : (mk m t l).thr = t := rfl

@[simp] theorem lk_mk (m : FsTree 𝔸 (thrSig 𝔸 S) X) (t l) : (mk m t l).lk = l := rfl

theorem eta (σ : St 𝔸 S X) : mk σ.main σ.thr σ.lk = σ := rfl

@[simp] theorem smul_main (π : FinPerm 𝔸) (σ : St 𝔸 S X) : (π • σ).main = π • σ.main := rfl

@[simp] theorem smul_thr (π : FinPerm 𝔸) (σ : St 𝔸 S X) : (π • σ).thr = π • σ.thr := rfl

@[simp] theorem smul_lk (π : FinPerm 𝔸) (σ : St 𝔸 S X) : (π • σ).lk = π • σ.lk := rfl

theorem smul_mk (π : FinPerm 𝔸) (m : FsTree 𝔸 (thrSig 𝔸 S) X) (t l) :
    π • mk m t l = mk (π • m) (π • t) (π • l) := rfl

/-- The tree of a thread. -/
def tree (σ : St 𝔸 S X) : Thr 𝔸 → Option (Tree (thrSig 𝔸 S).R X)
  | .inl a => (σ.thr.val a).map fun e => e.1.1
  | .inr _ => some σ.main.1

/-- The threads: the main thread, and the children. -/
def threads (σ : St 𝔸 S X) : Finset (Thr 𝔸) := σ.thr.dom.disjSum Finset.univ

/-- Give the thread `i` the tree `t`. -/
noncomputable def setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) : St 𝔸 S X :=
  match i with
  | .inl a =>
    match σ.thr.val a with
    | some e => mk σ.main (σ.thr.insert a (Tree.fs 𝔸 t, e.2)) σ.lk
    | none => σ
  | .inr _ => mk (Tree.fs 𝔸 t) σ.thr σ.lk

/-- A new child, joinable. -/
noncomputable def addThr (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) : St 𝔸 S X :=
  mk σ.main (σ.thr.insert a (Tree.fs 𝔸 t, ThrMode.joinable)) σ.lk

/-- The child `a` is gone. -/
def dropThr (σ : St 𝔸 S X) (a : 𝔸) : St 𝔸 S X := mk σ.main (σ.thr.erase a) σ.lk

/-- The child `a` is detached. -/
def detach (σ : St 𝔸 S X) (a : 𝔸) : St 𝔸 S X :=
  match σ.thr.val a with
  | some e => mk σ.main (σ.thr.insert a (e.1, ThrMode.detached)) σ.lk
  | none => σ

/-- The lock `ℓ` is in the state `s`. -/
def setLock (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) : St 𝔸 S X := mk σ.main σ.thr (σ.lk.insert ℓ s)

/-- The lock `ℓ` is gone. -/
def dropLock (σ : St 𝔸 S X) (ℓ : 𝔸) : St 𝔸 S X := mk σ.main σ.thr (σ.lk.erase ℓ)

/-- The child `a` is joinable, and has ended. -/
def JoinReady (σ : St 𝔸 S X) (a : 𝔸) : Prop :=
  ∃ t, σ.thr.val a = some (t, ThrMode.joinable) ∧ Ended t.1

/-- The child `a` is joinable, and has not ended. -/
def JoinWait (σ : St 𝔸 S X) (a : 𝔸) : Prop :=
  ∃ t, σ.thr.val a = some (t, ThrMode.joinable) ∧ ¬ Ended t.1

/-- The child `a` is joinable. -/
def Joinable (σ : St 𝔸 S X) (a : 𝔸) : Prop := ∃ t, σ.thr.val a = some (t, ThrMode.joinable)

/-- A thread with the tree `t` may take a step in `σ`: it has not ended, it is not at an `acquire` of a
lock that is held, and it is not at a `join` of a child that has not ended. -/
def EnabledT (σ : St 𝔸 S X) (t : Tree (thrSig 𝔸 S).R X) : Prop :=
  ¬ Ended t ∧ (∀ (ℓ : 𝔸) κ, t = Tree.node ⟨.inr .acquire, ℓ⟩ κ → σ.lk.val ℓ ≠ some LockSt.held) ∧
    ∀ (a : 𝔸) κ, t = Tree.node ⟨.inr .join, a⟩ κ → ¬ σ.JoinWait a

/-- The thread `i` is enabled in `σ`. -/
def Enabled (σ : St 𝔸 S X) (i : Thr 𝔸) : Prop := ∃ t, σ.tree i = some t ∧ σ.EnabledT t

open Classical in
/-- The enabled threads. -/
noncomputable def enabled (σ : St 𝔸 S X) : Finset (Thr 𝔸) := σ.threads.filter σ.Enabled

/-- Every thread has ended, and the main thread is `ret x`. -/
def Done (σ : St 𝔸 S X) (x : X) : Prop :=
  σ.main.1 = Tree.ret x ∧ ∀ a e, σ.thr.val a = some e → Ended e.1.1

/-- The state with the main thread `c` and nothing else. -/
noncomputable def init (c : Tree (thrSig 𝔸 S).R X) : St 𝔸 S X :=
  mk (Tree.fs 𝔸 c) FMap.empty FMap.empty

end St

/-- The step that faults. -/
noncomputable def abort {Y : Type u} : Tree (schedSig 𝔸 S).R Y :=
  Tree.node ⟨.inr .abort, PUnit.unit⟩ fun r => PEmpty.elim r

open Classical in
/-- `ret σ` if `p`, and a fault if not. -/
noncomputable def retIf (p : Prop) (σ : St 𝔸 S X) : Tree (schedSig 𝔸 S).R (St 𝔸 S X) :=
  if p then Tree.ret σ else abort

/-- One step of the thread `i` of `σ`, at the node `a ▹ κ`. -/
noncomputable def stepNode (σ : St 𝔸 S X) (i : Thr 𝔸) :
    (a : (thrSig 𝔸 S).Act) → ((thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X) →
      Tree (schedSig 𝔸 S).R (St 𝔸 S X)
  | ⟨.inl k, v⟩, κ => Tree.node ⟨.inl k, v⟩ fun b => Tree.ret (σ.setTree i (κ b))
  | ⟨.inr .fork, _⟩, κ =>
    Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun a =>
      Tree.ret ((σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit)))
  | ⟨.inr .stop, _⟩, _ => ⊥
  | ⟨.inr .join, a⟩, κ => retIf (σ.JoinReady a) ((σ.setTree i (κ PUnit.unit)).dropThr a)
  | ⟨.inr .detach, a⟩, κ => retIf (σ.Joinable a) ((σ.setTree i (κ PUnit.unit)).detach a)
  | ⟨.inr .newlock, _⟩, κ =>
    Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun ℓ => Tree.ret ((σ.setTree i (κ ℓ)).setLock ℓ LockSt.free)
  | ⟨.inr .acquire, ℓ⟩, κ =>
    retIf (σ.lk.val ℓ = some LockSt.free) ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.held)
  | ⟨.inr .release, ℓ⟩, κ =>
    retIf (σ.lk.val ℓ = some LockSt.held) ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.free)
  | ⟨.inr .destroy, ℓ⟩, κ =>
    retIf (σ.lk.val ℓ = some LockSt.free) ((σ.setTree i (κ PUnit.unit)).dropLock ℓ)

/-- One step of the thread `i` of `σ`. -/
noncomputable def step (σ : St 𝔸 S X) (i : Thr 𝔸) : Tree (schedSig 𝔸 S).R (St 𝔸 S X) :=
  match σ.tree i with
  | none => ⊥
  | some t => t.elim (fun _ => ⊥) (stepNode σ i) ⊥

open Classical in
/-- The body of the loop: exit if every thread has ended and the main thread is `ret x`; if not,
pick an enabled thread and take its step. -/
noncomputable def body (σ : St 𝔸 S X) : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X) :=
  if h : ∃ x, σ.Done x then Tree.ret (Sum.inl h.choose)
  else Tree.node ⟨.inr .pick, ⟨σ.enabled⟩⟩ fun i =>
    (step σ i).bind fun σ' => Tree.ret (Sum.inr σ')

/-- The program of the pool `σ`. -/
noncomputable def run (σ : St 𝔸 S X) : Tree (schedSig 𝔸 S).R X := Tree.dagger body σ

end SSA
