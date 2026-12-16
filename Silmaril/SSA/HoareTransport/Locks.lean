module

public import Silmaril.SSA.HoareTransport.Scheduling
import Silmaril.Proofs.SSA.HoareTransport.Locks

/-! # Composing refinements on Neel Krishnaswami's two-lock program -/

public section

namespace Silmaril.SSA.HoareTransport

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed
open scoped Pointwise

universe u

variable {A W : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W}

/-- Both scripts preserve the owned resource on every return. Even
under strong fairness, total correctness detects the reversed lock order.
The proof transports the positive judgments through both refinements. -/
theorem locks_contract (he : M.Equivariant) (h : W) (swap : Bool) :
    let c := St.init (Locks.program swap)
    let P : Set W := {h}
    let Q : Set (PUnit × W) := {(PUnit.unit, h)}
    Plain.PartialCorrectness (scheduled M PUnit .strong) P c Q ∧
      (Plain.TotalCorrectness (scheduled M PUnit .strong) P c Q ↔ swap = false) :=
  Proofs.locks_contract he h swap

end Silmaril.SSA.HoareTransport
