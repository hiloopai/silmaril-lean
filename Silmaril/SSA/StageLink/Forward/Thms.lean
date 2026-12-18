module

public import Silmaril.SSA.StageLink.Results.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Shared.Defs
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Defs
import Silmaril.Proofs.SSA.StageLink.Forward

/-! Result premises for Neel Krishnaswami's forward simulation and lazy environment.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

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

/-- Supply the four result fields of the released forward hypothesis.
Its backward hypothesis (including `fz`), tightness and marking law remain inputs. -/
theorem fwdHyp (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {fz : Y ⊕ A' → Y} {own : W → Finset 𝔸}
    (back : BackHyp M sem E fz own G)
    (tight : ∀ q B N l acc q', E.move q B N l acc q' → N = B)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    SSA.Vc314fd3e.SC.Pool.FwdHyp M sem E fz own G (Rs G (Machine.namesPost J₀) c τ) F
      (Sum.map id τ) (Tree.go c) (Jr G (Machine.namesPost J₀)) :=
  Proofs.fwdHyp hc ht hJ back tight mark

/-- Name the actual lazy environment over the liberal environment. This uses
support of the *underlying* invariant in addition to `UnifHypR`. No `fz` is required. -/
theorem named_lazyOf {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {sd : Finset 𝔸}
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) (sub : sd ⊆ G)
    (hJ : Supports (↑G : Set 𝔸) J₀) (named : E.Named G)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) F).Named G :=
  Proofs.named_lazyOf H sub hJ named mark

end SSA.Pool.StageLink
