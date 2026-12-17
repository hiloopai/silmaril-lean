module

public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawRuns.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool Machine
open scoped Pointwise ProdAlg

namespace Ve04d168e.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem LeR.of_pools_valid (hW : NomSepAlg.W1 𝔸 W) {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (h : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      Known E D₁ (Cfg.one T t c p o) q → Known E D₁ (Cfg.one T t c' p o) q →
      Valid M sem E (fun _ => Set.univ) Sp t (D₁, Cfg.one T t c p o, q) →
      Valid M sem E (fun _ => Set.univ) Sp t (D₁, Cfg.one T t c' p o, q) →
      PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q) : LeR M sem Sp D c c' p :=
  have key : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q :=
    fun E _ D₁ q t T o hD hSt hSo hF =>
      h E D₁ q t T o hD hSt hF (hSt.known (hv.sup.mono (Finset.coe_subset.2 hD)))
        (hSt.known (hv'.sup.mono (Finset.coe_subset.2 hD)))
        (hv.valid hW hD hSt hSo hF) (hv'.valid hW hD hSt hSo (fits_one_iff.1 hF))
  ⟨hv, hv', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSo hF => (key E D₁ q t T o hD hSt hSo hF).le,
    fun E _ D₁ q t T o hD hSt hSo hF => (key E D₁ q t T o hD hSt hSo hF).stuck⟩

end Ve04d168e.SC.Pool.Proofs

end SSA
