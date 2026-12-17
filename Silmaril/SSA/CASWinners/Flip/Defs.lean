module

public import Silmaril.SSA.CASWinners.Competition.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

/-! Neel Krishnaswami’s `flip_cas` from *ssa-v2*,
`notes/concurrent/ra/cas.md` §6, as a tree of the erased RA pool. -/

@[expose] public section
namespace SSA.CASWinners.Flip

open Nom RAV
open Atomic (asig)
variable {A X : Type}

abbrev Program (A X : Type) := Tree (thrSig A (Atomic.asig A)).R X

/-- A contender ignores the CAS reply and ends. -/
noncomputable def child (l : A) (d : Val A) : Program A X :=
  Tree.node ⟨.inl (.inr .cas), (l, Val.num 0, d)⟩ fun _ =>
    Tree.node ⟨.inr .stop, PUnit.unit⟩ PEmpty.elim

/-- Join both children before reclaiming and freeing the cell. -/
noncomputable def collect (out : Val A → X) (l a b : A) : Program A X :=
  Tree.node ⟨.inr .join, a⟩ fun _ =>
    Tree.node ⟨.inr .join, b⟩ fun _ =>
      Tree.node ⟨.inl (.inr .unshare), l⟩ fun w =>
        Tree.node ⟨.inl (.inl Std.SEOpD16.free), l⟩ fun _ => Tree.ret (out w)

/-- Fork in program order. Either contender may perform the first CAS. -/
noncomputable def race (out : Val A → X) (l : A) : Program A X :=
  Tree.node ⟨.inr .fork, PUnit.unit⟩ (Sum.elim
    (fun a => Tree.node ⟨.inr .fork, PUnit.unit⟩ (Sum.elim
      (collect out l a) (fun _ => child l (.num 2))))
    (fun _ => child l (.num 1)))

/-- Use identity to return the unshared value or test equality to 1 as in §6. -/
noncomputable def program (out : Val A → X) : Program A X :=
  Tree.node ⟨.inl (.inr .allocAt), Val.num 0⟩ (race out)

variable [DecidableEq A] [Infinite A] [Nominal A X]

/-- Count history extensions. Allocation, stuttering, singleton resets
(unshare) and removal do not extend a history. For this program the
only extending action is a CAS that returns success. -/
noncomputable def writes (m n : Mem A) : ℕ := by
  classical
  exact if ∃ (l : A) (h H : Hist A), m.val l = some ⟨h⟩ ∧ n.val l = some ⟨H⟩ ∧
    h.firstTs = H.firstTs ∧ h.lastTs < H.lastTs then 1 else 0

/-- The constructors of `RPoolExitsV` with a sum along the very same
pool steps. There is no restriction on which thread the scheduler runs. -/
inductive Counted : St A (Atomic.asig A) X × Views A → Mem A → Finset A →
    X → RA.View A → Mem A → ℕ → Prop where
  | done {c m x} : c.1.Done x → Counted c m ∅ x (c.2.view Thr.main) m 0
  | step {c c' m m' n B C x V k} :
    RPoolStep (Atomic.mach A) c m B c' m' → Counted c' m' C x V n k →
    Counted c m (B ∪ C) x V n (writes m m' + k)

/-- Before reaching its return, the prefix uses only atomic-machine
actions, fork, join and stop. In particular no child returns a value. -/
inductive Head : Program A X → Prop where
  | act {k v κ} : Head (Tree.node ⟨.inl k, v⟩ κ)
  | fork {κ} : Head (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ)
  | join {a κ} : Head (Tree.node ⟨.inr .join, a⟩ κ)
  | stop {κ} : Head (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)

/-- A well-founded fork/join prefix, with a singleton pool at return.
There is an enabled thread at each nonterminal state. -/
inductive Isolated : St A (Atomic.asig A) X × Views A → Mem A → Prop where
  | ret {V x m} : Isolated (St.init (Tree.ret x), Views.init V) m
  | more {σ vs m} (heads : ∀ i t, σ.tree i = some t → Head t)
      (enabled : ∃ i, σ.Enabled i) (safe : ¬ RPoolFault (Atomic.mach A) (σ, vs) m)
      (next : ∀ B d n, RPoolStep (Atomic.mach A) (σ, vs) m B d n → Isolated d n) :
      Isolated (σ, vs) m

end SSA.CASWinners.Flip
