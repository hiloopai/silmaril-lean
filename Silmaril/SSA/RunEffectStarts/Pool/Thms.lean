module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Thms

import Silmaril.Proofs.SSA.RunEffectStarts.Pool

/-! Fitting starts in **Neel Krishnaswami**'s *ssa-v2*.
Silmaril proofs for `notes/concurrent/invariant-safety.md` §7.10
(L1–L4, L6) at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. -/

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

/-- Sequence read-only trees using a reservation-indexed return post.
Test the continuation only at the unchanged part and values supported
by the original reservation. Its bound may use any finite set of names. -/
theorem RoR.bind_of_post {Y : Type u} [Nominal A Y]
    (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {c : Tree (thrSigF A F S).R X} {d : X → Tree (thrSigF A F S).R Y}
    {Mid : Finset A → Set (X × Part A W F)}
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    (hc : ValidRuns M sem Mid (fun _ => ∅) D c p) (ro : RoR M sem D c p)
    (next : ∀ K x, D ⊆ K → supp x ⊆ D → (x, p) ∈ Mid K → ∃ J, RoR M sem J (d x) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    RoR M sem D (c.bind d) p :=
  EffectStartsProofs.bind_of_post hw hm he hi hs hd hp hc ro next hv

end SSA.Pool
