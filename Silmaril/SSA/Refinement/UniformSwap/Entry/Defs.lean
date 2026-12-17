module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif2.Thms

/-!
# Replacing private loop inputs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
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

/-- A square observed at each valid entry, with an invariant supported by
the parameters. There is no condition on names lost by the map. -/
structure Square (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop
    extends UnifHypRev M sem (Machine.namesPost J) J' sd c c' τ where
  stable : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ x p, (x, p) ∈ J → (π • x, π • p) ∈ J
  round : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ Machine.namesPost J D →
    LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p

/-- Replace one private name in the *source input*. All other data,
including the arbitrary external context, stay fixed. -/
def Swaps (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ x p, (x, p) ∈ J → ∀ D : Finset 𝔸, sd ∪ supp x ∪ supp p ⊆ D →
    ∀ a ∈ supp x, a ∉ sd ∪ supp (τ x) ∪ supp p → ∀ b ∉ D,
      LeRev M sem (insert b D) (Tree.dagger c x) (Tree.dagger c (FinPerm.swap a b • x)) p

/-- Two tests at a cut. In the first the observer has halted. -/
inductive Signal
  | autonomous
  | marked

/-- The autonomous test starts *now*, without a search for a later
observer state. The marked test requires a single infinite run. -/
def Signal.holds (z : Signal) (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (q : E.Q) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Y) : Prop :=
  match z with
  | .autonomous => (∀ B N l b q', ¬ E.move q B N l b q') ∧ (sys M sem E).Div (D, σ, q)
  | .marked => Infs M sem E D σ q

/-- One fixed context accepts the source at x, but rejects it for
*every* fresh replacement of a. Only the indicated input changes.
The extra name is known, so subsequent allocations must avoid it. -/
def Signal.isolates (z : Signal) (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (u : A → Tree (thrSigF 𝔸 Fml S).R Y) (sd : Finset 𝔸) (x : A) (p : Part 𝔸 W Fml) (a : 𝔸) : Prop :=
  ∃ (E : Env 𝔸 W Fml Y) (_ : MulAction (FinPerm 𝔸) E.Q) (q : E.Q) (t : 𝔸)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Y),
    sd ∪ supp x ∪ supp p ⊆ D ∧ Known E D σ q ∧ GoodRev M sem D σ (E.part q) ∧
    σ.pool.val t = some (u x, p) ∧ z.holds M sem E q D σ ∧
    ∀ b ∉ D, ¬ z.holds M sem E q (insert b D) (σ.setThr t (u (FinPerm.swap a b • x)) p)

/-- Isolation by either infinite test. -/
def Isolates (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (u : A → Tree (thrSigF 𝔸 Fml S).R Y) (sd : Finset 𝔸) (x : A) (p : Part 𝔸 W Fml) (a : 𝔸) : Prop :=
  ∃ z : Signal, z.isolates M sem u sd x p a

/-- No admitted private input atom can be isolated by either test. -/
def NoIsolation (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ x p, (x, p) ∈ J → ∀ a ∈ supp x, a ∉ sd ∪ supp (τ x) ∪ supp p →
    ¬ Isolates M sem (Tree.dagger c) sd x p a

end SSA.Pool.UniformSwap
