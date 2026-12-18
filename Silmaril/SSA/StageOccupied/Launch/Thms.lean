module

public import Silmaril.SSA.StageOccupied.Defs
public import Silmaril.SSA.StageForward.Batch.Thms
import Silmaril.Proofs.SSA.StageOccupied.Launch

/-! Independent extension of Neel Krishnaswami’s §4.15. The start
argument adapts Silmaril's StageForward.launch_of_run. -/

public section

universe u

namespace SSA.Pool.StageOccupied
open StageForward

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
open SSA.Vc314fd3e.SC.Pool.Env (goOn)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {τ : A → X} {own : W → Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (BackHyp PreStart)
open SSA.Vc314fd3e.SC.Pool (PEHyp FwdHyp)
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}
  {fz : Y ⊕ X → Y}

open SSA.Ve2a996fe.SC.Pool (LzSt)

/-- A local launch uses a code restriction on just this mapped batch,
without either universal S3 moves or the multi-round S4 premise. -/
theorem launch
    (h : UnifHypR M sem J J' sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    {n : ℕ} (pos : 0 < n)
    (forward : FwdHyp M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) (StageLink.Jr G J))
    (no : NoNode E) (idle : o.pool.pool = FMap.empty) (free : o.free = ∅)
    (code : NoCreate (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))) :
    let g := (liberal M sem E (fun _ => False)).part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one Tbl.nil t (b (τ a)) p none) g o D →
    Fits sem (Cfg.one Tbl.nil t (c a) p none) g →
    Launch M sem E own G J c τ D Tbl.nil t a p none o n :=
  Proofs.launch h sdG ha mem pos forward no idle free code

/-- All sufficiently large positive widths work in this fragment. -/
theorem active_batches
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (forward : FwdHyp M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) (StageLink.Jr G J))
    (no : NoNode E) (idle : o.pool.pool = FMap.empty) (free : o.free = ∅)
    (code : ∀ v, NoCreate (c v)) :
    let H := liberal M sem E (fun _ => False)
    let g := H.part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one Tbl.nil t (b (τ a)) p none) g o D →
    Fits sem (Cfg.one Tbl.nil t (c a) p none) g →
    Infs M sem H D (Cfg.one Tbl.nil t (Tree.dagger c a) p none) o →
    Active M sem H t (D, Cfg.one Tbl.nil t (Tree.dagger c a) p none, o) →
    ∃ k, 0 < k ∧ ∀ n, k ≤ n → PublicBatch M sem E G J J' c b τ D Tbl.nil t a p none o n :=
  Proofs.active_batches h cmp sdG ha mem forward no idle free code

end SSA.Pool.StageOccupied
