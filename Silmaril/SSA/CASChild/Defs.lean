module

public import Silmaril.SSA.CASContinuation.Thms

@[expose] public section
namespace SSA.CASChild

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Physical observations for Neel Krishnaswami’s *ssa-v2*,
`notes/concurrent/ra/cas.md` §6. No additional machine or scheduler. -/

/-- The original ghost-free RA scheduler with the atomic signature. -/
abbrev Pool (A X : Type) [DecidableEq A] [Nominal A X] := St A (Atomic.asig A) X
abbrev Cfg (A X : Type) [DecidableEq A] [Nominal A X] := Pool A X × Views A

/-- Retain the result and the last-value heap, modulo restriction of fresh names. -/
def Returns (c : Cfg A X) (m : Mem A) (z : Res A (X × Heap A)) : Prop :=
  ∃ B x n, RPoolExits (Atomic.mach A) c m B x n ∧ Res.mk B (x, erase n) = z

/-- Inclusion of the three observations on safe physical pools. Deadlock
is tracked separately from ordinary output. No fairness is imposed. -/
structure Le (c : Cfg A X) (m : Mem A) (d : Cfg A X) (n : Mem A) : Prop where
  returns : ∀ z, Returns c m z → Returns d n z
  diverges : RPoolDiverges (Atomic.mach A) c m → RPoolDiverges (Atomic.mach A) d n
  deadlocks : RPoolDeadlocks9BA (Atomic.mach A) c m → RPoolDeadlocks9BA (Atomic.mach A) d n

/-- Equality on safe physical configurations, including possible deadlock. -/
structure Same (c : Cfg A X) (m : Mem A) (d : Cfg A X) (n : Mem A) : Prop where
  left : ¬ RPoolFaults (Atomic.mach A) c m
  right : ¬ RPoolFaults (Atomic.mach A) d n
  forward : Le c m d n
  backward : Le d n c m

end
end SSA.CASChild
