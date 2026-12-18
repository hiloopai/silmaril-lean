module

public import Silmaril.SSA.StageReader.Progress.Thms
public import Silmaril.SSA.StageLink.Forward.Thms
import Silmaril.Proofs.SSA.StageReader.Initial

/-! The first boundary of Neel Krishnaswami’s marked loop comparison.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {D G : Finset 𝔸} {p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {a : A} {T : Tbl 𝔸 W Fml}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}

/-- Start the boundary relation at a fitting external singleton whose original
loop has a marked run. There are no old threads yet. -/
theorem initial {q : E.Q}
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (run : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p tk) q) :
    let pub := Cfg.one T t (Tree.dagger b (τ a)) p tk
    Next M sem E own J₀ J' sd G c b τ D T t a p tk (LibSt.start S Y (E.part q) q) 1 (D, pub, q) pub :=
  Proofs.initial unif sdG hJ back gd ha mem st fit run

/-- Transfer infinite marked behavior from the original loop to the public loop.
The forward hypothesis asks for positive gated batches at reachable boundaries. -/
theorem loop_inf {q : E.Q}
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (run : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p tk) q)
    (forward : BatchProgress M sem E own J₀ J' sd G c b τ D t
      (D, Cfg.one T t (Tree.dagger b (τ a)) p tk, q)) :
    Infs M sem E D (Cfg.one T t (Tree.dagger b (τ a)) p tk) q :=
  Proofs.loop_inf unif sdG hJ back gd ha mem st fit run forward

end SSA.Pool.StageReader
