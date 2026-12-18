module

public import Silmaril.SSA.StageLink.Results.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdStart.Thms
public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyS4.Shared.Defs
import Silmaril.Proofs.SSA.StageLink.Entry

/-! Entering Neel Krishnaswami’s split forward simulation.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.V79f482db.SC.Pool (StageOk)
open SSA.Vc314fd3e.SC.Pool (RoundPool)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {G sd D : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {R : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {a : A} {T : Tbl 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {p : Part 𝔸 W Fml}
  {o : LibSt 𝔸 S W Fml Y E.Q}

/-- Use the confined public round at `c' (τ a)` to start the split forward
simulation of `c a` against its result map. The mapped tree may contain names
that are unmade stand-ins. Only the auxiliary `PreStart` forgets that free
set. Both actual states in `FwdAt` use the original liberal state. -/
theorem enter (own : W → Finset 𝔸) (sdG : sd ⊆ G) (hc : FunSupports (↑sd : Set 𝔸) c)
    (ht : FunSupports (↑sd : Set 𝔸) τ) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (goNamed : (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go c)).Named D)
    (pre : PreStart M sem E G R F D (Cfg.one T t (c' (τ a)) p tk)
      ((SSA.SC.Pool.Env.liberal M sem E F).part o) o D)
    (fit : Fits sem (Cfg.one T t (c' (τ a)) p tk) ((SSA.SC.Pool.Env.liberal M sem E F).part o)) :
    let g := (SSA.SC.Pool.Env.liberal M sem E F).part o
    let σr := Cfg.one T t (c a) p tk
    let σl := Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p tk
    let x := LzSt.start S Y g o D
    StageOk M sem J sd G c c' τ D σr g o ∧
    PreStart M sem E G R F D σl g (SSA.Vc314fd3e.SC.Pool.LibSt.noFree o) D ∧
    SSA.Vf590ad4c.SC.Pool.FwdAt M sem E own G R F (Sum.map id τ) (Tree.go c) 1 [] ⟨∅⟩ x
      (D, σr, (x.pool, g, o)) (D, σl, .inl x) :=
  Proofs.enter own sdG hc ht ha mem goNamed pre fit

end SSA.Pool.StageLink
