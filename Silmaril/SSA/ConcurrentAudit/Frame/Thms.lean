module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms

import Silmaril.Proofs.SSA.ConcurrentAudit.Frame

/-! New framing results for Neel Krishnaswami's *ssa-v2*, concurrent model §5.8.
The simulations adapt Krishnaswami's `Thread/TEqFrameRun` from safe cuts to
base trees with a persistent invariant. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {J : Tree S.R X → W → Prop} {E : Env A W} {h f w : W}
  {c c' : Tree S.R X} {D : Finset A}

/-- All four observations transport to a larger part when the frame names
are known. Only the source needs a persistent invariant. -/
theorem frame_refinement (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J) (hc : J c h)
    (hr : M.RefNom D c c' h) (j : Join h f w) (sf : supp f ⊆ D) :
    M.RefNom D c c' w :=
  Proofs.frame_refinement w1 hj hc hr j sf

/-- For a movable tree, the test for read-only behavior at the owned part
already gives the predicate on every extension. -/
theorem ro_iff (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J) (hc : J c h) :
    M.psiRo X D c h ↔ M.RoAt (D ∪ supp h) c h :=
  Proofs.ro_iff w1 hj hc

/-- For a movable tree, testing nonblocking at the owned part suffices.
The test there still ranges over all fitting named environments. -/
theorem nb_iff (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J) (hc : J c h) :
    M.psiNb X D c h ↔ M.NbAt D c h :=
  Proofs.nb_iff w1 hj hc

open DetCounter in
/-- Krishnaswami’s token-taking action is movable. It has one outcome
alone and blocks beside the held token. -/
theorem det_separates (D : Finset A) :
    (∃ J, (mach A).PersInv J ∧ J takeT Tok.absent) ∧
    (mach A).OneOut takeT Tok.absent ∧ ¬ (mach A).psiDet PUnit D takeT Tok.absent :=
  Proofs.det_separates D

end SSA.ConcurrentAudit
