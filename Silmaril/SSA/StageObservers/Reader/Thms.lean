module

public import Silmaril.SSA.StageObservers.Reduction.Thms
public import Silmaril.SSA.StageReader.Feedback.Defs
import Silmaril.Proofs.SSA.StageObservers.Reader

/-! A sufficient condition for the forward marked clause of Neel Krishnaswami's
SC loop comparison. See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Compare)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

variable [MulAction (FinPerm 𝔸) E.Q] {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : A → X}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {sd D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : Option Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {G : Finset 𝔸} {own : W → Finset 𝔸}

open SSA.SC.Pool.Env (liberal)
open SSA.Ve2a996fe.SC.Pool (BackHyp)
open StageForward (Launch)

/-- Remove external collections. Request launches only at reachable reader
boundaries where the original liberal loop needs the principal and no
finite bottom cutoff admits infinitely many marks. -/
theorem loop_inf
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (cmp : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (marks : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p tk) q) :
    let H := withoutCollection E
    let σ := Cfg.one T t (Tree.dagger c a) p tk
    let σ' := Cfg.one T t (Tree.dagger b (τ a)) p tk
    (NeedsPrincipal M sem H t (D, σ, q) → ¬ MarksAtCutoff M sem H D T t c a p tk q → Infs M sem H D σ q →
      ∀ K T' a' p' tk' o π v m, D ⊆ K → (sys M sem H).Reach (D, σ', q) v →
        Supports (↑K : Set 𝔸) a' → (a', p') ∈ Machine.namesPost J₀ K →
        StageReader.Next M sem H own J₀ J' sd G c b τ K T' t a' p' tk' o π v m →
        NeedsPrincipal M sem (liberal M sem H (fun _ => False)) t (K, Cfg.one T' t (Tree.dagger c a') p' tk', o) →
        ¬ MarksAtCutoff M sem (liberal M sem H (fun _ => False)) K T' t c a' p' tk' o →
        ∀ k, 0 < k → ∃ n, k ≤ n ∧ Launch M sem H own G (Machine.namesPost J₀) c τ K T' t a' p' tk' o n) →
    Infs M sem E D σ' q :=
  Proofs.loop_inf h cmp sdG hJ back gd ha mem st fit marks

end SSA.Pool.StageObservers
