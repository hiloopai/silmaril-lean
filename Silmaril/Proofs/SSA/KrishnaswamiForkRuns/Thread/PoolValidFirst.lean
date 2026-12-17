module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFirst.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool

namespace Ve04d168e.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem ValidRuns.not_thrFault (hs : HasStart S X sem D p)
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) :
    ∃ (D₁ : Finset 𝔸) (o : Option Fml), D ⊆ D₁ ∧ ¬ ThrFault M sem D₁ c p o := by
  obtain ⟨E, _, D₁, q, t, T, o, hD, hK, hF⟩ := hs
  have hok := hv.runs E D₁ q t T o hD hK (stopOk_empty o) (fits_one_iff.1 hF) D₁ _ q
    Relation.ReflTransGen.refl
  refine ⟨D₁, o, hD, fun hf => hok.nofault ⟨t, c, p, FMap.val_single_self _ _, ?_⟩⟩
  rwa [show (Cfg.one T t c p o).tok.val t = o from tokOne_val_self t o]

end Ve04d168e.SC.Pool.Proofs

end SSA
