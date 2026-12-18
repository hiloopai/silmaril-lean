module

public import Silmaril.SSA.StageLink.Results.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Shared.Defs
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Defs

/-! Independent proofs for Neel Krishnaswami's stage proposal. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

variable {G : Finset 𝔸} {J₀ : Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

open SSA.Ve2a996fe.SC.Pool

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

namespace Proofs

theorem fwdHyp (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {fz : Y ⊕ A' → Y} {own : W → Finset 𝔸}
    (back : BackHyp M sem E fz own G)
    (tight : ∀ q B N l acc q', E.move q B N l acc q' → N = B)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    SSA.Vc314fd3e.SC.Pool.FwdHyp M sem E fz own G (Rs G (Machine.namesPost J₀) c τ) F
      (Sum.map id τ) (Tree.go c) (Jr G (Machine.namesPost J₀)) := by
  exact
    { back := back
      tight := tight
      fEq := mark
      tEq := fun π hπ z => (read_supported ht π hπ z).symm
      dEq := fun π hπ z => (hc.resume π hπ z).symm
      jEq := fun π hπ _ _ h => Jr.smul hJ π hπ h
      res := fun z _ π hz hπ => ⟨z, π, hz, rfl, hπ, rfl⟩ }

theorem named_lazyOf {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {sd : Finset 𝔸}
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) (sub : sd ⊆ G)
    (hJ : Supports (↑G : Set 𝔸) J₀) (named : E.Named G)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) F).Named G := by
  have lib := SSA.SC.Pool.Env.Named.liberal H.hW H.hM H.hE H.hI H.hsem named mark
  exact SSA.Ve2a996fe.SC.Pool.Env.Named.lazy H.hW H.hM H.hE H.hI H.hsem
    (fun π hπ _ _ _ h => Rs.smul (H.hcs.mono (Finset.coe_subset.mpr sub))
      (H.hτs.mono (Finset.coe_subset.mpr sub)) hJ π hπ h)
    lib (fun π hπ q h => mark π hπ q.env h) (fun _ _ _ => rfl)

end Proofs

end SSA.Pool.StageLink
