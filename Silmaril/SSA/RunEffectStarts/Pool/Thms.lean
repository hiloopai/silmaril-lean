module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Thms

import Silmaril.Proofs.SSA.RunEffectStarts.Pool

/-! Fitting starts in **Neel Krishnaswami**'s *ssa-v2*.
Silmaril proofs for `notes/concurrent/invariant-safety.md` §7.10
(L1, L6) at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. -/

public section

namespace SSA.Pool

universe u
open Nom SepAlg
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

/-- A full unheld lock needs a precise invariant with a witness
compatible with the entire owned part. -/
theorem HasStart.free_compatible {ℓ : A} {R : F} {p₀ : Part A W F}
    (hs : HasStart S X sem D p) (full : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    Precise sem R ∧ ∃ r ∈ sem R, ∃ z, Join p r z :=
  EffectStartsProofs.free_compatible hs full

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {e : X}

/-- A supported return separates the full comparison with bottom
from the nonblocking comparison exactly when the part admits a start. -/
theorem hasStart_iff_ret_not_le_bot (he : Supports (↑D : Set A) (Tree.ret e : Tree (thrSigF A F S).R X)) :
    HasStart S X sem D p ↔ ¬ LeRet M sem D (Tree.ret e) ⊥ p :=
  EffectStartsProofs.hasStart_iff_ret_not_le_bot he

end SSA.Pool
