module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Closed
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitDeadlock.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOverPlus.Deadlock

/-!
# The only outcome of Neel Krishnaswami's N3 lock-and-join pattern

This result is on the raw history machine, before erasure.
-/

public section

namespace SSA.Refinement.ClosedOverPlus

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

variable {R : Over M Mem} {F : Type} [Nominal A F] {sem : F → Set (Part A W F)}
  {s : Finset A} {c : Tree (thrSigF A F S).R X} {h : W} {V : RA.View A} {m : Mem}

/-- A parent creates and holds a lock, then joins a child waiting for that lock.
Given run validity and a current owned view, deadlock is possible and there is
no fault, divergence or exit. The SC base actions need not satisfy I0. -/
theorem deadlock_only {Post : Finset A → Set (X × Part A W F)} (shape : Deadlock A S F X c)
    (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hc : R.CurAt V h m) :
    outRPlus R.MR (St.init (Tree.forget c), Views.init V) m = some {none} :=
  Proofs.deadlock_only shape hv hc

end SSA.Refinement.ClosedOverPlus
