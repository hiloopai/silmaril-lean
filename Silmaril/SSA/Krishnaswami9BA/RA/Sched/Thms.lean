module

public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Sched

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

variable {MR}

/-- A run that exits has a view of the main thread at the exit. -/
theorem RPoolExits.exitsV {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (h : RPoolExits MR c m B x m') : ∃ V, RPoolExitsV MR c m B x V m' :=
  RPoolExits.proof_exitsV h

/-- A run that reaches a configuration from which a run ends in a deadlock ends in a deadlock. -/
theorem RPoolDeadlocks9BA.of_reaches {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    (hr : RPoolReaches MR c m c' m') (h : RPoolDeadlocks9BA MR c' m') : RPoolDeadlocks9BA MR c m := by
  obtain ⟨c'', m'', hr', hs⟩ := h
  exact ⟨c'', m'', hr.trans hr', hs⟩

/-- A step to a configuration from which a run diverges begins a run that diverges. -/
theorem RPoolDiverges.of_step {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hs : RPoolStep MR c m B c' m') (h : RPoolDiverges MR c' m') : RPoolDiverges MR c m :=
  RPoolDiverges.proof_of_step hs h

/-- A run that reaches a configuration from which a run diverges begins a run that diverges. -/
theorem RPoolDiverges.of_reaches {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    (hr : RPoolReaches MR c m c' m') (h : RPoolDiverges MR c' m') : RPoolDiverges MR c m := by
  induction hr with
  | refl => exact h
  | step hs _ ih => exact .of_step hs (ih h)

/-! ## The RA pool and the SC pool, step by step -/

section Over

variable {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem)

/-- **The view of the main thread grows**: a step of the RA pool does not lower it.  An action
of the model does not lower the view of its thread, `join`, `acquire` and `destroy` join a view
to it, and the main thread is never dropped. -/
theorem RPoolStep.view_main_le {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep R.MR c m B c' m') : c.2.view Thr.main ≤ c'.2.view Thr.main :=
  RPoolStep.proof_view_main_le R h

/-- The view of the main thread at the exit of a run is above its view at the start. -/
theorem RPoolExitsV.view_le {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (h : RPoolExitsV R.MR c m B x V m') : c.2.view Thr.main ≤ V := by
  induction h with
  | done _ => exact le_rfl
  | step hs _ ih => exact (hs.view_main_le R).trans ih

end Over

end RAV

end SSA
