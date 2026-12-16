module

public import Silmaril.SSA.MixedSCBounds.Lower.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
import Silmaril.Proofs.SSA.MixedSCBounds.Pool

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

namespace Below

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S (Heap 𝔸)} {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)}
  (low : Below M N) {X : Type} [Nominal 𝔸 X] {σ τ : St 𝔸 S X} {𝒱 : Views 𝔸}
  {m : Mem 𝔸} {h' : Heap 𝔸} {B : Finset 𝔸}

include low

theorem poolFault (h : M.PoolFault σ (erase m)) : RPoolFault N (σ, 𝒱) m :=
  Proofs.SSA.MixedSCBounds.Below.poolFault low h

/-- Literal step lifting. Private names must avoid the additional
support forgotten by SC. The scheduler retains all lock states. -/
theorem step (hn : ¬ RPoolFault N (σ, 𝒱) m) (hs : M.PoolStep σ (erase m) B τ h')
    (hd : Disjoint B (supp 𝒱 ∪ supp m)) :
    ∃ 𝒰 m', RPoolStep N (σ, 𝒱) m B (τ, 𝒰) m' ∧ erase m' = h' :=
  Proofs.SSA.MixedSCBounds.Below.step low hn hs hd

variable (he : M.Equivariant)
include he

/-- Preserve the entire nominal exit: result and final heap together.
No hypothesis about freshness of the given SC run is needed. -/
theorem exits (hn : ¬ RPoolFaults N (σ, 𝒱) m) {x : X} (h : M.PoolExits σ (erase m) B x h') :
    ∃ C y U n, RPoolExitsV N (σ, 𝒱) m C y U n ∧ Res.mk B (x, h') = Res.mk C (y, erase n) :=
  Proofs.SSA.MixedSCBounds.Below.exits low he hn h

theorem diverges (hn : ¬ RPoolFaults N (σ, 𝒱) m) (h : M.PoolDiverges σ (erase m)) :
    RPoolDiverges N (σ, 𝒱) m :=
  Proofs.SSA.MixedSCBounds.Below.diverges low he hn h

/-- A finite SC endpoint can be reached up to simultaneous renaming
of the scheduler (including locks) and the heap. -/
theorem reaches (hn : ¬ RPoolFaults N (σ, 𝒱) m) (h : M.PoolReaches σ (erase m) τ h') :
    ∃ (π : FinPerm 𝔸) (us : Views 𝔸) (z : Mem 𝔸), RPoolReaches N (σ, 𝒱) m (π • τ, us) z ∧ π • h' = erase z :=
  Proofs.SSA.MixedSCBounds.Below.reaches low he hn h

theorem not_faults (hn : ¬ RPoolFaults N (σ, 𝒱) m) : ¬ M.PoolFaults σ (erase m) :=
  Proofs.SSA.MixedSCBounds.Below.not_faults low he hn

/-- With nonblocking base actions only an unfinished scheduler with
no enabled thread can be stuck. Such a deadlock lifts as well. -/
theorem deadlocks (hb : ∀ a w, M.step a w ≠ some ∅) (hn : ¬ RPoolFaults N (σ, 𝒱) m)
    (h : M.PoolDeadlocks σ (erase m)) : RPoolDeadlocks9BA N (σ, 𝒱) m :=
  Proofs.SSA.MixedSCBounds.Below.deadlocks low he hb hn h

end Below

end Silmaril.SSA.MixedSCBounds
