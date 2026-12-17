module

public import Silmaril.SSA.CASChoice.Runs.Defs
import Silmaril.Proofs.SSA.CASChoice.Runs
import Silmaril.Proofs.SSA.CASChoice.Toss

/-! Operational equality for Neel Krishnaswami's §6 example, with the
entire incoming history memory as frame. No typing premises. -/

public section
namespace SSA.CASChoice

open Nom RAV CASWinners
variable {A : Type} [DecidableEq A] [Infinite A] (V : RA.View A) (m : Mem A)

theorem cas_outR : outR (machine A) (casPool A, Views.init V) m = choices id m :=
  Proofs.cas_outR V m

theorem flip_outR : outR (machine A) (flipPool A, Views.init V) m = choices id m :=
  Proofs.flip_outR V m

/-- The Boolean source terms have equal closed RA outcomes, including
the full memory and the possibility of fault or divergence. -/
theorem flipCas_eq_flip :
    outR (machine A) (casPool A, Views.init V) m =
      outR (machine A) (flipPool A, Views.init V) m :=
  (cas_outR V m).trans (flip_outR V m).symm

theorem number_outR : outR (machine A) (numberPool A, Views.init V) m = choices toNum m :=
  Proofs.number_outR V m

theorem pick_outR : outR (machine A) (pickPool A, Views.init V) m = choices toNum m :=
  Proofs.pick_outR V m

/-- Numeric choice with no extension of the frozen pure signature. -/
theorem number_eq_pick :
    outR (machine A) (numberPool A, Views.init V) m =
      outR (machine A) (pickPool A, Views.init V) m :=
  (number_outR V m).trans (pick_outR V m).symm

/-- Deadlock is checked separately because it is absent from `outR`. -/
theorem both_total : Total (casPool A) V m ∧ Total (flipPool A) V m :=
  Proofs.both_total V m

theorem numeric_total : Total (numberPool A) V m ∧ Total (pickPool A) V m :=
  Proofs.numeric_total V m

theorem cas_possible (b : Bit) :
    ∃ B U, RPoolExitsV (machine A) (casPool A, Views.init V) m B b U m :=
  Proofs.cas_possible V m b

variable {V m} {B : Finset A} {b : Bit} {U : RA.View A} {n : Mem A}

/-- Both directions preserve every exit component, even the private
names and the main view. The relabelling is only between machines. -/
theorem cas_run :
    RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n ↔
      RPoolExitsV (Atomic.mach A) (St.init (Flip.program isOne), Views.init V) m B b U n :=
  Proofs.cas_run

theorem flip_run :
    RPoolExitsV (machine A) (flipPool A, Views.init V) m B b U n ↔ B = ∅ ∧ U = V ∧ n = m :=
  Proofs.flip_run

theorem cas_clean (h : RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n) :
    n = m ∧ Disjoint B (supp (𝔸 := A) m) ∧ V ≤ U ∧ Disjoint B (supp (𝔸 := A) V) ∧
      ∃ l ∈ B, ∃ t : ℕ, 0 < t ∧ U = V.set l t :=
  Flip.clean (Flip.supported fun π w => ((tested A).equiv none π w).symm) (cas_run.1 h)

variable {X : Type} [Nominal A X] {f : Bit → X} {x : X}

omit [Infinite A] in
theorem toss_supported (fixed : ∀ (π : FinPerm A) b, π • f b = f b) :
    HasSupp (toss (A := A) f) :=
  Proofs.toss_supported fixed

theorem toss_isolated (hs : HasSupp (toss (A := A) f)) (V : RA.View A) (m : Mem A) :
    Flip.Isolated (St.init (toss f), Views.init V) m :=
  Proofs.toss_isolated hs V m

theorem toss_exits (hs : HasSupp (toss (A := A) f)) :
    RPoolExitsV (Atomic.mach A) (St.init (toss f), Views.init V) m B x U n ↔
      B = ∅ ∧ U = V ∧ n = m ∧ ∃ b, x = f b :=
  Proofs.toss_exits hs

end SSA.CASChoice
