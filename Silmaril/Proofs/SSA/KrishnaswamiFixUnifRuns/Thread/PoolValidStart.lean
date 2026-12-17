module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidStart.lean
   Revision 952a19cc2f180390b1094bccffd6788e76e9a6da.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem FixUnifProofs.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : HasStart S X sem D p) : HasStart S X sem D' (π • p) := by
  obtain ⟨D₁, g, t, T, o, -, hK, hF⟩ := h.quiet
  have hK₀ : Known (Env.quiet 𝔸 W Fml X) D₁
      (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o) g :=
    hK.known fun ρ _ => Tree.smul_bot ρ
  have hone : π • (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o : Cfg 𝔸 S W Fml X) =
      Cfg.one (π • T) (π t) ⊥ (π • p) (π • o) := by
    rw [Cfg.smul_one, Tree.smul_bot]
  have hK₁ : Known (Env.quiet 𝔸 W Fml X) (D₁.map π.toEmbedding)
      (Cfg.one (π • T) (π t) (⊥ : Tree (thrSigF 𝔸 Fml S).R X) (π • p) (π • o)) (π • g) := by
    rw [← hone]
    exact ⟨Env.quiet_named _, supports_map_smul π hK₀.pool, supports_map_smul π hK₀.state⟩
  have hFit : Fits sem (Cfg.one (π • T) (π t) (⊥ : Tree (thrSigF 𝔸 Fml S).R X) (π • p) (π • o))
      (π • g) := by
    rw [← hone]
    exact (hF ⊥).smul hsem π
  exact (HasStart.of_start (D := ∅) (Finset.empty_subset _) hK₁.start hFit).any

theorem FixUnifProofs.hasStart (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (h : ValidRuns M sem Post Sp D c p) :
    ValidRuns M sem (fun D => {y | y ∈ Post D ∧ HasStart S X sem ∅ y.2}) Sp D c p := by
  have hb := ValidRuns.bind hW hM hE hI hsem (d := Tree.ret) (sd := ∅)
    (Post := fun D => {y | y ∈ Post D ∧ HasStart S X sem ∅ y.2})
    (fun π _ x => Tree.smul_ret π x) (Finset.empty_subset _) h
    fun D' z r _ hz hm => by
      by_cases hs : HasStart S X sem D' r
      · exact ValidRuns.ret hz fun D'' hD => ⟨hQ _ _ hD hm, hs.any⟩
      · exact ValidRuns.of_not_hasStart hs hz
  rwa [Tree.bind_ret] at hb

end Pool

end SSA
