module

public import Silmaril.SSA.Refinement.UniformSwap.Entry.Thms

/-!
# Testing private names at finite SC batches

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-- The continuation and its surroundings need no common name outside
`F`. Drop *only* the parent's outbox entry. Keep every live thread,
the table, run tokens, residual resources and the observer's state. -/
def Separated {Q : Type u} [MulAction (FinPerm 𝔸) Q] (F : Finset 𝔸)
    (next : Tree (thrSigF 𝔸 Fml S).R Y) (σ : Cfg 𝔸 S W Fml (Y ⊕ A)) (t : 𝔸) (q : Q) : Prop :=
  ∃ C P : Finset 𝔸, Supports (↑C : Set 𝔸) next ∧ Supports (↑P : Set 𝔸) (σ.dropOut t) ∧
    Supports (↑P : Set 𝔸) q ∧ C ∩ P ⊆ F

/-- After a marked prefix, either the batch has no live descendants
at feedback, or the names shared across the cut are available from the
initial names, projected backedge and returned part. -/
def ClearBatch (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (o : Option Fml)
    (E : Env 𝔸 W Fml (Y ⊕ A)) [MulAction (FinPerm 𝔸) E.Q] (q : E.Q) (m : ℕ) : Prop :=
  let U := sys M sem E
  ∀ v w V σ z x r, U.Reach (D, Cfg.one T t (Tree.rounds c m a) p o, q) v →
    U.move v true w → U.Reach w (V, σ, z) → σ.out.val t = some (Sum.inr x, r) →
    σ.pool.dom = ∅ ∨ Separated (D ∪ supp (τ x) ∪ supp r) (Tree.dagger c x) σ t z

/-- At each admitted source start, arbitrarily long batches pass the
test. The lengths may depend on the observer. No bound on internal
steps, number of threads or length of the marked prefix is required. -/
def Checkpoints (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ D a p, sd ∪ supp a ⊆ D → (a, p) ∈ J →
    ∀ (E : Env 𝔸 W Fml (Y ⊕ A)) [MulAction (FinPerm 𝔸) E.Q] T t o q, Start E D T t p o q →
      Fits sem (Cfg.one T t (c a) p o) (E.part q) →
      ∀ n, ∃ m ≥ n, ClearBatch M sem c τ D T t a p o E q m

/-- One fixed fitting start. Every sufficiently long batch has a
marked prefix with live descendants and an indispensable shared
atom outside the available names. These paths can be unrelated. -/
def RecurringOverlap (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∃ D a p, sd ∪ supp a ⊆ D ∧ (a, p) ∈ J ∧
    ∃ (E : Env 𝔸 W Fml (Y ⊕ A)) (_ : MulAction (FinPerm 𝔸) E.Q), ∃ T t o q,
      Start E D T t p o q ∧ Fits sem (Cfg.one T t (c a) p o) (E.part q) ∧
      ∃ n, ∀ m ≥ n, ∃ v w V σ z x r i,
        (sys M sem E).Reach (D, Cfg.one T t (Tree.rounds c m a) p o, q) v ∧
        (sys M sem E).move v true w ∧ (sys M sem E).Reach w (V, σ, z) ∧
        σ.out.val t = some (Sum.inr x, r) ∧ (x, r) ∈ J ∧ σ.pool.dom.Nonempty ∧
        i ∈ supp x ∧ i ∉ D ∪ supp (τ x) ∪ supp r ∧
        (∀ C : Finset 𝔸, Supports (↑C : Set 𝔸) (Tree.dagger c x) → i ∈ C) ∧
        (∀ P : Finset 𝔸, Supports (↑P : Set 𝔸) (σ.dropOut t) → Supports (↑P : Set 𝔸) z → i ∈ P)

end SSA.Pool.UniformSwap
