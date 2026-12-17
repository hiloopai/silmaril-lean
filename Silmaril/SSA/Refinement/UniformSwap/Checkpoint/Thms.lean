module

public import Silmaril.SSA.Refinement.UniformSwap.Checkpoint.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Checkpoints
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Overlap

/-!
# Preserving infinitely marked runs via source checkpoints

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

/-- A finite reserve can be chosen apart from any fixed prefix.
Rename the backedge without changing any remaining thread or the observer. -/
theorem separated_entry (H : Square M sem J J' sd c c' τ)
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {e : Q}
    {v : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : A} {r : Part 𝔸 W Fml}
    (base : sd ⊆ D) (mem : (x, r) ∈ J)
    (sep : Separated (D ∪ supp (τ x) ∪ supp r) (Tree.dagger c x) v t e)
    (V : Finset 𝔸) :
    ∃ R : Finset 𝔸, ∃ y, ∃ ρ : FinPerm 𝔸, Disjoint R V ∧
      (y, r) ∈ J ∧ τ y = τ x ∧ supp y ⊆ D ∪ R ∪ supp (τ x) ∪ supp r ∧
      (∀ i ∈ D, ρ i = i) ∧ ρ • r = r ∧ ρ • v.dropOut t = v.dropOut t ∧
      ρ • e = e ∧ ρ • Tree.dagger c x = Tree.dagger c y :=
  Proofs.separated_entry H base mem sep V

/-- A one-way all-observers square and source checkpoints preserve
infinitely marked runs. No finite branching assumption is needed. -/
theorem infs_of_checkpoints (H : Square M sem J J' sd c c' τ)
    (points : Checkpoints M sem J sd c τ) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J) (st : Start E D T t p o q)
    (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q :=
  Proofs.infs_of_checkpoints H points hd hx st fit yes

/-- When finite supports exist, failure singles out one atom in all
supports on each side of the cut. -/
theorem not_separated_iff {Q : Type u} [MulAction (FinPerm 𝔸) Q] {e : Q}
    {w : Tree (thrSigF 𝔸 Fml S).R Y} {v : Cfg 𝔸 S W Fml (Y ⊕ A)} {C P F : Finset 𝔸}
    (hw : Supports (↑C : Set 𝔸) w) (hv : Supports (↑P : Set 𝔸) (v.dropOut t))
    (he : Supports (↑P : Set 𝔸) e) :
    ¬ Separated F w v t e ↔ ∃ i ∉ F,
      (∀ K : Finset 𝔸, Supports (↑K : Set 𝔸) w → i ∈ K) ∧
      (∀ V : Finset 𝔸, Supports (↑V : Set 𝔸) (v.dropOut t) → Supports (↑V : Set 𝔸) e → i ∈ V) :=
  Proofs.not_separated_iff hw hv he

/-- Failure of the guard for a valid square has finite marked witnesses
at every sufficiently large batch size from one fixed start. -/
theorem not_checkpoints_iff_overlap (H : Square M sem J J' sd c c' τ) :
    ¬ Checkpoints M sem J sd c τ ↔ RecurringOverlap M sem J sd c τ :=
  ⟨Proofs.overlap_of_not_checkpoints H, Proofs.not_checkpoints_of_overlap⟩

end SSA.Pool.UniformSwap
