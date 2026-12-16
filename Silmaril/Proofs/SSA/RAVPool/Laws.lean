module

public import Silmaril.Proofs.SSA.RAVPool.Refinement
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {p : Part A U F} {D : Finset A} {V : RA.View A} {l : A}

theorem acquireRelease (hm : ∀ K L, K ⊆ L → Sp K ⊆ Sp L)
    (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D) (hp : supp (𝔸 := A) p.1 ⊆ D)
    (hs : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp)
      D V (acquireN l (releaseN l c)) p)
    (ht : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp) D V c p) :
    Refines H sem Sp D V (acquireN l (releaseN l c)) c p := by
  have trans (d : Tree (thrSigF A F S).R X) :=
    H.rSafeD_iff (sem := sem) (Q := fun _ => Set.univ) (c := d) (fun _ _ _ => Set.Subset.rfl) hm hc hv hp
  exact (refine_iff hm hc hv hp).mpr (LeSRev.acquire_release ((trans _).mp hs) ((trans _).mp ht))

theorem wholeRelease (hm : ∀ K L, K ⊆ L → Sp K ⊆ Sp L)
    (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D) (hp : supp (𝔸 := A) p.1 ⊆ D)
    (he : ∀ (π : FinPerm A) (φ : F) (w : Part A W F), w ∈ sem φ → π • w ∈ sem (π • φ))
    {Q : F} {p₀ : Part A U F} (hw : Join p₀ (SSA.cell U l (LCell.full false Q)) p)
    (hs : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp)
      D V (acquireN l (releaseN l c)) p)
    (ht : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp) D V c p) :
    Related H sem Sp D V (acquireN l (releaseN l c)) c p := by
  have h := (refine_iff hm hc hv hp).mp (acquireRelease hm hc hv hp hs ht)
  have hw' := H.eraseP_join hw
  rw [H.eraseP_cell] at hw'
  have both := EquivSRev.acquire_release H.sc_w1 H.sc_equivariant he hw' h.safe h.safe'
  exact ⟨(refine_iff hm hc hv hp).mpr both.1, (refine_iff hm hc hv hp).mpr both.2⟩

end SSA.RAV.OpenPool.Proofs
