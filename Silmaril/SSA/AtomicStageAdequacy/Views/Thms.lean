module

public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Views

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.RAV SSA.Nom

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) W} {c d : St 𝔸 S X × Views 𝔸} {m n : W} {B : Finset 𝔸}

/-- Krishnaswami's scheduler needs just growth at the machine
actions to preserve the main view. No SC simulation is required. -/
theorem step_mono (hg : ViewGrows N) (h : RPoolStep N c m B d n) :
    c.2.view Thr.main ≤ d.2.view Thr.main :=
  Proofs.SSA.AtomicStageAdequacy.step_mono hg h

theorem exit_mono (hg : ViewGrows N) {x : X} {V : RA.View 𝔸}
    (h : RPoolExitsV N c m B x V n) : c.2.view Thr.main ≤ V := by
  induction h with
  | done => exact le_rfl
  | step hs _ ih => exact (step_mono hg hs).trans ih

end Silmaril.SSA.AtomicStageAdequacy
