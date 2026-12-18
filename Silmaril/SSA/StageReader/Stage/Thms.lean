module

public import Silmaril.SSA.StageReader.Stage.Defs
public import Silmaril.SSA.StageReader.Feedback.Thms
public import Silmaril.SSA.StageReader.Resumed.Thms
public import Silmaril.SSA.StagePrefix.Stage.Thms
import Silmaril.Proofs.SSA.StageReader.Stage

/-! The backward marked stage of Neel Krishnaswami’s loop comparison.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open StageLink (Rs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q} {D G sn : Finset 𝔸} {g : Part 𝔸 W Fml}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {root : 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- From a valid public round with a marked run through the shut gate,
obtain external marked behavior or re-entry after an external mark.
The external pool may already contain old threads. -/
theorem stage
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (free : Disjoint (supp (𝔸 := 𝔸) g.1) o.free)
    (start : Resumed M sem E G (Tree.go b) (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) s) :
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    Valid M sem H (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) root
      (D, σ, .inl (LzSt.start S Y g o sn)) →
    Infs M sem (H.gate fun _ => False) D σ (.inl (LzSt.start S Y g o sn), false) →
    (sys M sem E).Inf s ∨ AfterMark M sem E own J₀ J' sd G c b τ D root s :=
  Proofs.stage unif sdG hJ back pre free start

end SSA.Pool.StageReader
