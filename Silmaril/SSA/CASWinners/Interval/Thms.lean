module

public import Silmaril.SSA.CASWinners.Interval.Defs
import Silmaril.Proofs.SSA.CASWinners.Interval.Tenure

/-! The view proof adapts Neel Krishnaswami's `RPoolStep.view_main_le`
to a surviving thread of the atomic machine, using `Atomic.viewGrows`
without an erasure to SC. -/


public section
namespace SSA.CASWinners

open Nom RAV RAV.Atomic CASOutcomes
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {c d : St A (Atomic.asig A) X × Views A} {m n : Mem A} {B : Finset A} {i : Thr A}

/-- Every surviving thread's view grows across every step of the atomic RA pool. -/
theorem pool_view_le (step : RPoolStep (Atomic.mach A) c m B d n)
    (before : i ∈ c.1.threads) (after : i ∈ d.1.threads) :
    c.2.view i ≤ d.2.view i :=
  Proofs.pool_view_le step before after

variable {Fam Fml : Type} [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {l : A} {h : Hist A}

/-- A sufficient cutoff is stable over all pool interleavings of one tenure, even
when the holder has not seen the latest message. -/
theorem tenure_unlock (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (run : Tenure sem app Q J l i c m d n)
    (old : m.val l = some ⟨h⟩) (chain : h.Chain) (last : h.lastVal = .num 1)
    (seen : h.firstTs ≤ (c.2.view i).ts l) (past : Past h (.num 1) ((c.2.view i).ts l)) :
    MustWrite l (.num 1) (.num 0) (d.2.view i) n :=
  Proofs.tenure_unlock L mono ex run old chain last seen past

/-- The view produced by a winning CAS suffices throughout the tenure.
Only the lock location needs an initial chain. -/
theorem tenure_after_take (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {m₀ : Mem A} {V : RA.View A} (e : m₀.val l = some ⟨h⟩) (hc : h.Chain)
    (take : Step l (.num 0) (.num 1) V m₀ (.inr .unit) (c.2.view i) m)
    (run : Tenure sem app Q J l i c m d n) :
    MustWrite l (.num 1) (.num 0) (d.2.view i) n :=
  Proofs.tenure_after_take L mono ex e hc take run

/-- The same guarantee starting at a test-and-set that returned zero. -/
theorem tenure_after_exchange (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {m₀ : Mem A} {V : RA.View A} (e : m₀.val l = some ⟨h⟩) (hc : h.Chain)
    (take : (Atomic.mach A).ActStep ⟨.inr .xchg, ((l, .num 1), V)⟩ m₀ B (.num 0, c.2.view i) m)
    (run : Tenure sem app Q J l i c m d n) :
    MustWrite l (.num 1) (.num 0) (d.2.view i) n :=
  Proofs.tenure_after_exchange L mono ex e hc take run

end SSA.CASWinners
