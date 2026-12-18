module

public import Silmaril.SSA.StageForward.Transfer.Thms
import Silmaril.Proofs.SSA.StageForward.Batch

/-! The F0 alternative and positive public batches.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.SC.Pool (LibSt)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {τ : A → X} {own : W → Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (PreStart)
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}

/-- Batch both bodies without changing the result map or either invariant. -/
theorem unif_rounds (h : UnifHypR M sem J J' sd c b τ) (n : ℕ) :
    UnifHypR M sem J J' sd (Tree.rounds c n) (Tree.rounds b n) τ :=
  Proofs.unif_rounds h n

/-- Every sufficiently long batch admitting a guarded simulation works. -/
theorem active_batches
    (h : UnifHypR M sem J J' sd c b τ) (hle : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D) (named : E.Named D) :
    let H := liberal M sem E (fun _ => False)
    let g := H.part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D →
    Fits sem (Cfg.one T t (c a) p tk) g →
    Infs M sem H D (Cfg.one T t (Tree.dagger c a) p tk) o →
    Active M sem H t (D, Cfg.one T t (Tree.dagger c a) p tk, o) →
    ∃ k, 0 < k ∧ ∀ n, k ≤ n → Launch M sem E own G J c τ D T t a p tk o n →
      PublicBatch M sem E G J J' c b τ D T t a p tk o n :=
  Proofs.active_batches h hle sdG ha mem named

/-- F0 gives the public liberal loop directly. Only the active case needs
arbitrarily large widths with a guarded simulation. -/
theorem alternative
    (h : UnifHypR M sem J J' sd c b τ) (hle : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D) (named : E.Named D) :
    let H := liberal M sem E (fun _ => False)
    let g := H.part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D →
    Fits sem (Cfg.one T t (c a) p tk) g →
    Infs M sem H D (Cfg.one T t (Tree.dagger c a) p tk) o →
    (Active M sem H t (D, Cfg.one T t (Tree.dagger c a) p tk, o) →
      ∀ k, 0 < k → ∃ n, k ≤ n ∧ Launch M sem E own G J c τ D T t a p tk o n) →
    Infs M sem H D (Cfg.one T t (Tree.dagger b (τ a)) p tk) o ∨
      ∃ n, 0 < n ∧ PublicBatch M sem E G J J' c b τ D T t a p tk o n :=
  Proofs.alternative h hle sdG ha mem named

end SSA.Pool.StageForward
