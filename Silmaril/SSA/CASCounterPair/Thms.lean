module

public import Silmaril.SSA.CASCounterPair.Defs
import Silmaril.Proofs.SSA.CASCounterPair.Ownership

/-! Silmaril results about two threads using Neel Krishnaswami's original increment. -/

public section
namespace SSA.CASCounterPair

open Nom RAV
open Atomic hiding IFml IFam isem iapp
open CASUse
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Each contender runs with a half token. Join restores the full token. -/
theorem shared {s : Finset A} {l : A} (hl : l ∈ s) :
    Protocols.ATriple isem iapp s (atTok (IFml A) 1 l IFam.counter) (contend l)
      (fun _ => atTok (IFml A) 1 l IFam.counter) :=
  Proofs.shared hl

/-- Closed protocol triple from the empty resource. -/
theorem triple :
    Protocols.ATriple isem iapp ∅ (vpure A (IFam A) (IFml A) True) (client A)
      (fun _ V => {p | ∃ l, p ∈ atTok (IFml A) 1 l IFam.counter V}) :=
  Proofs.triple

theorem not_faults (m : Mem A) (V : RA.View A) :
    ¬ RPoolFaults (Atomic.mach A) (St.init (program A), Views.init V) m :=
  CASUse.closed_not_faults triple m V

end SSA.CASCounterPair
