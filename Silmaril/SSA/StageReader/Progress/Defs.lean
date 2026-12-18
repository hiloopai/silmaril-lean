module

public import Silmaril.SSA.StageReader.Feedback.Defs

/-! A sufficient forward premise for the Silmaril version of Neel Krishnaswami’s marked stage. -/

@[expose] public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

/-- The forward obligation on the boundaries used by the coinduction.
The root stays fixed. Only equal or larger reservations and externally reachable
states are tested. `Next.original` supplies the marked original loop run.
The batch length may depend on the entire boundary. -/
def BatchProgress (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd G : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A')
    (D₀ : Finset 𝔸) (root : 𝔸) (s₀ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) : Prop :=
  ∀ D T a p tk q π s m, D₀ ⊆ D → (sys M sem E).Reach s₀ s →
    Supports (↑D : Set 𝔸) a → (a, p) ∈ Machine.namesPost J₀ D →
    Next M sem E own J₀ J' sd G c b τ D T root a p tk q π s m →
    let H := Env.lazyOf M sem E G (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    let g := (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part q
    ∃ n, 0 < n ∧ Infs M sem (H.gate fun _ => False) D (Cfg.one T root (Tree.rounds b n (τ a)) p tk)
      (.inl (LzSt.start S Y g q D), false)

end SSA.Pool.StageReader
