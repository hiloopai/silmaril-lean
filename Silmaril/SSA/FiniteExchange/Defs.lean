module

public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-!
# Neel Krishnaswami's primitive and region exchange

New conditions on the pinned runs of *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Finitely many nominal outcomes of each primitive reached from this input.
Different representatives of a private name count only once. -/
def FiniteAt (M : Machine 𝔸 S W) (c : Tree S.R X) (w : W) : Prop :=
  ∀ a f v O, M.Reaches c w (Tree.node a f) v → M.step a v = some O → O.Finite

/-- Run both prefixes in this order and combine their results. -/
noncomputable def order (c : Tree S.R X) (d : Tree S.R Y) (f : X → Y → Z) : Tree S.R Z :=
  c.bind fun x => d.bind fun y => Tree.ret (f x y)

/-- The result-retaining instance of the primitive equation (I3) at one state.
The action arguments are fixed before either action runs. -/
def Square (M : Machine 𝔸 S W) (a b : S.Act) (w : W) : Prop :=
  M.out (Machine.two a b Prod.mk) w = M.out (Machine.two b a (fun y x => (x, y))) w

/-- An invariant on residual prefixes and the whole state. The conditions concern
single steps only. Bound names may always be chosen off the finite set D. -/
structure Guard (M : Machine 𝔸 S W) (R : Tree S.R X → Tree S.R Y → W → Prop) : Prop where
  next : ∀ c d w, R c d w → ∃ D : Finset 𝔸,
    Supports (↑D : Set 𝔸) c ∧ Supports (↑D : Set 𝔸) d ∧
    (∀ B u v, M.Step c w B u v → Disjoint B D → R u d v) ∧
    (∀ B u v, M.Step d w B u v → Disjoint B D → R c u v)
  left : ∀ a f d w, R (Tree.node a f) d w → ∃ O, M.step a w = some O ∧ O.Nonempty
  right : ∀ c b g w, R c (Tree.node b g) w → ∃ O, M.step b w = some O ∧ O.Nonempty
  square : ∀ a f b g w, R (Tree.node a f) (Tree.node b g) w → Square M a b w

/-- A prefix branches finitely on every extension of its precondition. -/
def FiniteOn (M : Machine 𝔸 S W) (c : Tree S.R X) (P : Set W) : Prop :=
  ∀ p ∈ P, ∀ g w, Join p g w → FiniteAt M c w

/-- Single-prefix ownership invariant. Each head is authorized on its owned
part. Every step preserves the external frame and reestablishes the invariant.
This constrains no choice set across different frames. -/
structure Cover (M : Machine 𝔸 S W) (pre : S.Act → W → Prop)
    (A : Tree S.R X → W → Prop) : Prop where
  head : ∀ a f p, A (Tree.node a f) p → pre a p
  live : ∀ a f p g w, A (Tree.node a f) p → Join p g w → ∃ O, M.step a w = some O ∧ O.Nonempty
  next : ∀ c p g w, A c p → Join p g w → ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c ∧
    ∀ B u v, M.Step c w B u v → Disjoint B D → ∃ p', Join p' g v ∧ A u p'

/-- Separated authorization of two action sets. The owned parts may
contain additional local frames, and the square must hold in every ambient frame. -/
def Separated (M : Machine 𝔸 S W) (c : Tree S.R X) (d : Tree S.R Y) (P Q : Set W) : Prop :=
  ∃ pre₁ pre₂ A B, Cover M pre₁ A ∧ Cover M pre₂ B ∧
    (∀ p ∈ P, A c p) ∧ (∀ q ∈ Q, B d q) ∧
    ∀ a b p q s g w, pre₁ a p → pre₂ b q → Join p q s → Join s g w → Square M a b w

end SSA.FiniteExchange
