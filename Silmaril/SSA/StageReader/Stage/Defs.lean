module

public import Silmaril.SSA.StageReader.Feedback.Defs

/-! Progress to the next stage of Neel Krishnaswami’s loop comparison. -/

@[expose] public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

/-- An actual external mark strictly in the prefix before re-entry.
Its endpoint and the enlarged reservation can be fixed before choosing
an original state that avoids any prescribed finite set. -/
def AfterMark (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd G : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A')
    (D : Finset 𝔸) (root : 𝔸) (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) : Prop :=
  ∃ s₁ s₂ s', (sys M sem E).Reach s s₁ ∧ (sys M sem E).move s₁ true s₂ ∧ (sys M sem E).Reach s₂ s' ∧
    ∃ K T a' p tk q π m, D ⊆ K ∧ (a', p) ∈ J' K ∧ LibOk E G q ∧
      ∀ av : Finset 𝔸, ∃ (a : A) (j : Finset 𝔸),
        Disjoint j (av ∪ K) ∧ Supports (↑(K ∪ j) : Set 𝔸) a ∧ τ a = a' ∧
        (a, p) ∈ Machine.namesPost J₀ (K ∪ j) ∧
        Next M sem E own J₀ J' sd G c b τ (K ∪ j) T root a p tk q π s' m

end SSA.Pool.StageReader
