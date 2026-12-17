module

public import Silmaril.SSA.CASChoice.Runs.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms

/-! Observations for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ra/cas.md`
§6. These definitions leave his programs, machine and scheduler unchanged. -/

@[expose] public section
namespace SSA.CASContinuation

open Nom RAV

variable {A : Type}

/-- Agreement outside a finite set of addresses. -/
def ViewEq (G : Finset A) (V W : RA.View A) : Prop :=
  ∀ a ∉ G, V.ts a = W.ts a

/-- Compare every entry, including non-last entries and gaps. Only
the publication view at addresses in `G` can differ. -/
def HistEq (G : Finset A) (h j : Hist A) : Prop :=
  ∀ t, Option.Rel (fun e f => e.1 = f.1 ∧ ViewEq G e.2 f.2) (h.msg t) (j.msg t)

/-- No cell is allocated at any address in `G`. Names stored as values
are compared literally, even dangling pointers into `G`. -/
def MemEq (G : Finset A) (m n : Mem A) : Prop :=
  ∀ a, Option.Rel (fun c d => a ∉ G ∧ HistEq G c.val d.val) (m.val a) (n.val a)

/-- Compare main, child and lock views, with the scheduler's own defaults. -/
def ViewsEq (G : Finset A) (v w : Views A) : Prop :=
  (∀ i, ViewEq G (v.view i) (w.view i)) ∧ (∀ a, ViewEq G (v.lock a) (w.lock a))

variable [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]

/-- Apply exactly the outcome map of `Over.CtxEq` to the atomic pool.
Outer `none` means possible fault. Inner `none` means possible divergence.
A returning element retains the result, last-value heap and name restriction.
No instruction is deleted. Deadlock is a separate observation. -/
noncomputable def observed (c : CASChoice.Pool A X × Views A) (m : Mem A) :
    Option (Set (Option (Res A (X × Heap A)))) :=
  (outR (CASChoice.machine A) c m).map (fun O => Option.map (over A).eraseRun '' O)

/-- Returning observations before a possible fault masks the outcome set. -/
def Returns (c : CASChoice.Pool A X × Views A) (m : Mem A) (z : Res A (X × Heap A)) : Prop :=
  ∃ B x n, RPoolExits (CASChoice.machine A) c m B x n ∧ Res.mk B (x, erase n) = z

/-- Compare the four kinds of runs independently, even on unsafe inputs. -/
structure Same (c : CASChoice.Pool A X × Views A) (m : Mem A)
    (d : CASChoice.Pool A X × Views A) (n : Mem A) : Prop where
  returns : ∀ z, Returns c m z ↔ Returns d n z
  faults : RPoolFaults (CASChoice.machine A) c m ↔ RPoolFaults (CASChoice.machine A) d n
  diverges : RPoolDiverges (CASChoice.machine A) c m ↔ RPoolDiverges (CASChoice.machine A) d n
  deadlocks : RPoolDeadlocks9BA (CASChoice.machine A) c m ↔ RPoolDeadlocks9BA (CASChoice.machine A) d n

end SSA.CASContinuation
