module

public import Silmaril.SSA.CASWinners.Ownership.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

@[expose] public section
namespace SSA.CASWinners

open Nom RAV RAV.Atomic
variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml] [Nominal A X]

/-- A finite interleaving in the actual RA pool during one tenure. The
thread persists, and at changes to the word there is an owner in G6.
The token fraction can change. No view condition is imposed. -/
inductive Tenure (sem : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
    (Q : Fam) (J : VAssn A Fam Fml) (l : A) (i : Thr A) :
    St A (Atomic.asig A) X × Views A → Mem A → St A (Atomic.asig A) X × Views A → Mem A → Prop where
  | refl {c m} : Tenure sem app Q J l i c m c m
  | step {c c' d m m' n B}
    (act : RPoolStep (Atomic.mach A) c m B c' m')
    (before : i ∈ c.1.threads) (after : i ∈ c'.1.threads)
    (held : m.val l ≠ m'.val l → ∃ q, Owns sem app Q J q l (c'.2.view i) m')
    (rest : Tenure sem app Q J l i c' m' d n) : Tenure sem app Q J l i c m d n

end SSA.CASWinners
