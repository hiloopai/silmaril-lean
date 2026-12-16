module

public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Over.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.RA.Sched

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

/-! ## The steps -/

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

variable {MR}

/-! ## The view of the main thread grows -/

/-- **The view of the main thread grows**: a step of the RA pool does not lower it, on a machine
whose steps do not lower the view.  An action of the model does not lower the view of its thread,
`join`, `acquire` and `destroy` join a view to it, and the main thread is never dropped. -/
theorem RPoolStep.view_main_le_of (hvg : ViewGrows MR) {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} (h : RPoolStep MR c m B c' m') : c.2.view Thr.main ≤ c'.2.view Thr.main :=
  RPoolStep.proof_view_main_le_of hvg h

/-- The view of the main thread at the exit of a run is above its view at the start. -/
theorem RPoolExitsV.view_le_of (hvg : ViewGrows MR) {c : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} {x : X} {V : RA.View 𝔸} (h : RPoolExitsV MR c m B x V m') :
    c.2.view Thr.main ≤ V := by
  induction h with
  | done _ => exact le_rfl
  | step hs _ ih => exact (hs.view_main_le_of hvg).trans ih

end RAV

end SSA
