module

public import Silmaril.SSA.StageObservers.Defs
import Silmaril.Proofs.SSA.StageObservers.Finite

/-! Bottom cutoffs and infinite marks in Neel Krishnaswami's SC pools.
See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Pointwise extension of each thread tree at bottom preserves the
existence of infinitely many marks, with equal pending results and the same observer. -/
theorem infs_mono {σ σ' : Cfg 𝔸 S W Fml Y} {D : Finset 𝔸} {q : E.Q}
    (pair : PRel (· ≤ ·) Eq σ σ') (run : Infs M sem E D σ q) :
    Infs M sem E D σ' q :=
  Proofs.infs_mono pair run

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- One bottom cutoff succeeds exactly when, from one positive width
onward, all feedback continuations allow infinitely many marks. -/
theorem marksAtCutoff_iff {A : Type u} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {a : A} {p : Part 𝔸 W Fml} {tk : Option Fml} {q : E.Q} :
    MarksAtCutoff M sem E K T t c a p tk q ↔
      ∃ k : ℕ, 0 < k ∧ ∀ n ≥ k, ∀ d : A → Tree (thrSigF 𝔸 Fml S).R Y,
        Infs M sem E K (Cfg.one T t (Tree.cutOff c d n a) p tk) q :=
  Proofs.marksAtCutoff_iff

variable [MulAction (FinPerm 𝔸) E.Q] {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : A → X}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {sd D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : Option Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}

/-- Forward marked transfer if a single bottom cutoff already marks infinitely. -/
theorem infs_of_cutoff
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (finite : MarksAtCutoff M sem E K T t c a p tk q) :
    Infs M sem E K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q :=
  Proofs.infs_of_cutoff h cmp sub larger ha mem st fit finite

end SSA.Pool.StageObservers
