module

public import Silmaril.SSA.RunCong.ThreadLaws.Defs

/-!
Building the order from valid pool comparisons.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem RunLaw.of_valid_pools (hW : NomSepAlg.W1 𝔸 W)
    (hc : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hc' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (h : ValidPools M sem Sp D c c' p) : LeR M sem Sp D c c' p := by
  have atStart (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
      (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml)
      (hD : D ⊆ D₁) (hs : Start E D₁ T t p o q) (ho : StopOk sem Sp o)
      (hf : Fits sem (Cfg.one T t c p o) (E.part q)) :
      PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q :=
    h E D₁ q t T o hD hs (hs.known (hc.sup.mono (Finset.coe_subset.2 hD)))
      (hs.known (hc'.sup.mono (Finset.coe_subset.2 hD)))
      (hc.valid hW hD hs ho hf) (hc'.valid hW hD hs ho (fits_one_iff.1 hf))
  exact ⟨hc, hc', showsLeS_iff.2 fun E _ D₁ q t T o hD hs ho hf =>
    (atStart E D₁ q t T o hD hs ho hf).le, fun E _ D₁ q t T o hD hs ho hf =>
    (atStart E D₁ q t T o hD hs ho hf).stuck⟩

end SSA.Pool
