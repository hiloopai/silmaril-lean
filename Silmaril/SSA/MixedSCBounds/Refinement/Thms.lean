module

public import Silmaril.SSA.MixedSCBounds.Refinement.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Refinement

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F I X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X]
  {El : I → Type} [∀ i, Nominal 𝔸 (El i)]
  {c : St 𝔸 (signature 𝔸 F El) X × Views 𝔸} {m : Mem 𝔸}

theorem matching_projection :
    Projection (X := X) (pool 𝔸 F El) (sc 𝔸 F El) erase (fun d n => Atomic.Chain n ∧ Matches d n) :=
  Proofs.SSA.MixedSCBounds.matching_projection

/-- Any invariant giving literal projection of RA steps suffices for
equality, since nonfaulting RA already lifts every strong SC run. -/
theorem out_eq_of_projection {P : St 𝔸 (signature 𝔸 F El) X × Views 𝔸 → Mem 𝔸 → Prop}
    (up : Projection (pool 𝔸 F El) (sc 𝔸 F El) erase P) (h : P c m)
    (hn : ¬ RPoolFaults (pool 𝔸 F El) c m) :
    (outR (pool 𝔸 F El) c m).map (fun O => Option.map (over 𝔸).eraseRun '' O) =
      (sc 𝔸 F El).withSched.out (run c.1) (erase m) :=
  Proofs.SSA.MixedSCBounds.out_eq_of_projection up h hn

variable (hn : ¬ RPoolFaults (pool 𝔸 F El) c m) (hc : Atomic.Chain m) (hi : Matches c m)
include hn hc hi

/-- Stuckness is an additional observation. Neither base machine
has a blocking action. -/
theorem deadlocks_iff : RPoolDeadlocks9BA (pool 𝔸 F El) c m ↔ (sc 𝔸 F El).PoolDeadlocks c.1 (erase m) :=
  Proofs.SSA.MixedSCBounds.deadlocks_iff hn hc hi

/-- Equality for the source outcome functions. The projection
uses the standard nominal erasure map only, not an atomic Over. -/
theorem out_eq :
    (outR (pool 𝔸 F El) c m).map (fun O => Option.map (over 𝔸).eraseRun '' O) =
      (sc 𝔸 F El).withSched.out (run c.1) (erase m) :=
  Proofs.SSA.MixedSCBounds.out_eq hn hc hi

end Silmaril.SSA.MixedSCBounds
