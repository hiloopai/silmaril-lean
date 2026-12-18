module

public import Silmaril.SSA.StageForward.Reader.Thms
public import Silmaril.SSA.StageForward.Split.Defs
import Silmaril.Proofs.SSA.StageForward.Split

/-! Instantiate the guarded simulation with the split stage invariant.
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

open SSA.Ve2a996fe.SC.Pool (BackHyp PreStart)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.Vf590ad4c.SC.Pool (FwdRunOk)
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}
  {fz : Y ⊕ X → Y}

/-- Recover an initialized guarded relation at a positive width. -/
theorem launch_of_run
    (h : UnifHypR M sem J J' sd c b τ) (hle : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    {n : ℕ} (pos : 0 < n)
    (forward : FwdHyp M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) (StageLink.Jr G J))
    (apart : ∀ u v w, Join u v w → Disjoint (own u) (own v))
    (moves : Moves M sem fz own c τ)
    (run : FwdRunOk M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (StageLink.Jr G J) J J' sd (Tree.rounds c n) (Tree.rounds b n) τ) :
    let g := (liberal M sem E (fun _ => False)).part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D →
    Fits sem (Cfg.one T t (c a) p tk) g →
    Launch M sem E own G J c τ D T t a p tk o n :=
  Proofs.launch_of_run h hle sdG ha mem pos forward apart moves run

/-- The one-way infinite-mark clause at a tight fitting singleton. All split
transition and invariant preservation obligations are explicit. -/
theorem loop_inf_of_split
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hle : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E fz own G)
    (tight : ∀ q B N l acc q', E.move q B N l acc q' → N = B)
    (apart : ∀ u v w, Join u v w → Disjoint (own u) (own v))
    (moves : Moves M sem fz own c τ)
    (keep : ∀ k, 0 < k → ∃ n, k ≤ n ∧ SSA.Vf590ad4c.SC.Pool.S4KeepOk M sem E fz own G
      (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False) (StageLink.Jr G (Machine.namesPost J₀))
      (Machine.namesPost J₀) J' sd (Tree.rounds c n) (Tree.rounds b n) τ)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (run : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p tk) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger b (τ a)) p tk) q :=
  Proofs.loop_inf_of_split h hle sdG hJ back tight apart moves keep gd ha mem st fit run

end SSA.Pool.StageForward
