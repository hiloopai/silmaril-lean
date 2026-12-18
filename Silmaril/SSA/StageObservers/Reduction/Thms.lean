module

public import Silmaril.SSA.StageObservers.Restriction.Thms
public import Silmaril.SSA.StageObservers.Cutoff.Thms
import Silmaril.Proofs.SSA.StageObservers.Reduction

/-! A reduction of the forward marked clause in Neel Krishnaswami's
uniformity problem. See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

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

/-- A finite bottom cutoff would suffice for every peer-only marked suffix.
No refinement premise is needed. -/
theorem needed_of_no_cutoff
    (h : UnifHypR M sem J J' sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (noCut : ¬ MarksAtCutoff M sem E K T t c a p tk q) :
    NeedsPrincipal M sem E t (K, Cfg.one T t (Tree.dagger c a) p tk, q) :=
  Proofs.needed_of_no_cutoff h sub larger ha mem st fit noCut

/-- When no finite bottom cutoff succeeds, deleting collections preserves
the marked observation for this particular observer in both directions. -/
theorem infs_iff_withoutCollection
    (h : UnifHypR M sem J J' sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (noCut : ¬ MarksAtCutoff M sem E K T t c a p tk q) :
    let σ := Cfg.one T t (Tree.dagger c a) p tk
    Infs M sem E K σ q ↔ Infs M sem (withoutCollection E) K σ q :=
  Proofs.infs_iff_withoutCollection h sub larger ha mem st fit noCut

/-- A failure survives deletion of collection moves, with the same starting
data. No peer-only suffix or finite bottom cutoff can supply its marks. -/
theorem restrict_failure
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (marks : Infs M sem E K (Cfg.one T t (Tree.dagger c a) p tk) q)
    (bad : ¬ Infs M sem E K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q) :
    let H := withoutCollection E
    let σ := Cfg.one T t (Tree.dagger c a) p tk
    Start H K T t p tk q ∧ NeedsPrincipal M sem H t (K, σ, q) ∧ ¬ MarksAtCutoff M sem H K T t c a p tk q ∧
      Infs M sem H K σ q ∧ ¬ Infs M sem H K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q :=
  Proofs.restrict_failure h cmp sub larger ha mem st fit marks bad

/-- Fix the input and both reservations. Testing all observers for forward
marked transfer is equivalent to testing noncollecting observers whose
original run needs the principal and admits no bottom cutoff with infinitely many marks. -/
theorem infs_iff_noncollecting
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D) :
    let σ := Cfg.one T t (Tree.dagger c a) p tk
    let σ' := Cfg.one T t (Tree.dagger b (τ a)) p tk
    (∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (q : E.Q),
      Start E K T t p tk q → Fits sem σ (E.part q) → Infs M sem E K σ q → Infs M sem E K σ' q) ↔
    (∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (q : E.Q),
      Start E K T t p tk q → Fits sem σ (E.part q) → Noncollecting E →
      NeedsPrincipal M sem E t (K, σ, q) → ¬ MarksAtCutoff M sem E K T t c a p tk q →
      Infs M sem E K σ q → Infs M sem E K σ' q) :=
  Proofs.infs_iff_noncollecting h cmp sub larger ha mem

end SSA.Pool.StageObservers
