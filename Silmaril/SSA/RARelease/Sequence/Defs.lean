module

public import Silmaril.SSA.RARelease.Traces.Thms

/-!
# Sequential reads and writes in the two RA machines

New comparison for Neel Krishnaswami's *ssa-v2* §9.5 with Dvir,
Kammar and Lahav's *A Denotational Approach to Release/Acquire
Concurrency* (ESOP 2024, full version, §§5–7).
-/

@[expose] public section

namespace SSA.RARelease.Sequence

open RADKL Nom

variable {n : ℕ} {V X : Type}

/-- Sequential first-order computation with arbitrary alternation and
exhaustive data-dependent branching. -/
inductive Prog (n : ℕ) (V X : Type)
  | ret (x : X)
  | get (i : Fin n) (next : V → Prog n V X)
  | put (i : Fin n) (value : V) (next : Prog n V X)

noncomputable def Prog.tree : Prog n V X → Tree (raSig ℕ V).R X
  | .ret x => Tree.ret x
  | .get i k => Tree.node (⟨.read, (n, i.val)⟩ : (raSig ℕ V).Act) fun v => (k v).tree
  | .put i v k => Silmaril.SSA.RAMovingFrame.storeThen n i.val v k.tree

/-- Embed a release-only tail. -/
def ofWrites (x : X) : List (Fin n × V) → Prog n V X
  | [] => .ret x
  | (i, v) :: ws => .put i v (ofWrites x ws)

/-- Embed the earlier read-prefix fragment. -/
def ofProgram : Program n V X → Prog n V X
  | .ret z => ofWrites z.result z.writes
  | .ask i k => .get i (fun v => ofProgram (k v))

/-- A release inserts an entire fresh segment, publishing its updated view. -/
noncomputable def extend (μ : Mem n V) (m : Msg n V) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  insert m μ

structure Publishes (μ : Mem n V) (a : View n) (m : Msg n V) : Prop where
  new : m ∉ μ
  advance : a m.loc < m.time
  update : m.view = Function.update a m.loc m.time
  valid : ValidMem (extend μ m)

/-- Exact sequential big-step evaluation, with no environment steps or
spontaneous forwarding. Reads reuse the existing operational semantics. -/
inductive Run : Prog n V X → Mem n V → View n → Mem n V → View n → X → Prop
  | ret {μ a x} : Run (.ret x) μ a μ a x
  | get {μ a i k b v ρ w x} (read : Eval μ (.load i) a b v)
      (next : Run (k v) μ b ρ w x) : Run (.get i k) μ a ρ w x
  | put {μ a k ρ w x} (m : Msg n V) (write : Publishes μ a m)
      (next : Run k (extend μ m) m.view ρ w x) : Run (.put m.loc m.val k) μ a ρ w x

/-- Exact inclusion on all downward rational states, comparing the
complete final memory (including interval starts), view and result. -/
def Matches (p q : Prog n V X) : Prop :=
  ∀ μ a ρ w x, ValidMem μ → Down μ a → Run p μ a ρ w x → Run q μ a ρ w x

/-- DKL concrete denotation with closed bind at every action. -/
noncomputable def Prog.concrete : Prog n V X → Traces.Beh n V X
  | .ret x => Traces.reads (.ret x)
  | .get i k => Traces.bind (Traces.reads (.load i)) fun v => (k v).concrete
  | .put i v k => Traces.bind (Traces.store i v) fun _ => k.concrete

/-- Retroactive presentation for closed ground computations (DKL Lemma 7.4). -/
noncomputable def Prog.abstractDen (p : Prog n V X) : Traces.Beh n V X :=
  Traces.Close AbstractStep p.concrete

end SSA.RARelease.Sequence
