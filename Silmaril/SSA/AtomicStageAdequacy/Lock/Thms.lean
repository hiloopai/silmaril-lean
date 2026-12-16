module

public import Silmaril.SSA.AtomicStageAdequacy.SC.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Lock

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open SSA.RAV.Atomic (APart machW obsLock)
open SSA.RAV.Atomic.Counting (IFam IFml flipSem)
open Silmaril.SSA.MixedSCBounds (sc)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Krishnaswami's atomic lock and ghost read. Preserve the entire
input memory as a frame, even at a stale initial view. -/
theorem lock_ra :
    RPoolTripleV (machW 𝔸 (IFam 𝔸)) (St.init (Tree.forget (obsLock (IFam 𝔸) (IFml 𝔸))))
      ((over 𝔸).upPre {emp}) {y | y.1 = Val.num 0 ∨ y.1 = Val.num 1} :=
  Proofs.SSA.AtomicStageAdequacy.lock_ra

/-- The same lock program on the strong SC scheduler with a
heap frame of arbitrary size. -/
theorem lock_sc :
    (sc 𝔸 (IFam 𝔸) (SSA.Ref.TyDen (Std.base 𝔸))).withSched.Triple
      (run (St.init (Tree.forget (obsLock (IFam 𝔸) (IFml 𝔸)))))
      {emp} {y | y.1 = Val.num 0 ∨ y.1 = Val.num 1} :=
  Proofs.SSA.AtomicStageAdequacy.lock_sc

end Silmaril.SSA.AtomicStageAdequacy
