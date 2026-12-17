module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Thms
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Order

/-!
# All five observations of a forward semantic square

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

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

/-- Use Krishnaswami’s square on runs, threadwise validity and finite
internal branching. Only the infinitely marked observation needs the
absence of recurring contact. -/
theorem leRet (H : UnifHypRev M sem (Machine.namesPost J) J' sd c c' τ)
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ sd, π i = i) → ∀ x p, (x, p) ∈ J → (π • x, π • p) ∈ J)
    (sq : ∀ D x p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) →
      (x, p) ∈ Machine.namesPost J D → LeRet M sem D (Tree.bind (c x) (Tree.rmap τ)) (c' (τ x)) p)
    (branch : LocalDivergence.FiniteBranching M sem (Y ⊕ A')) (no : ¬ Recurs M sem J sd c τ)
    (base : sd ⊆ D) (sx : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (entry : (a, p) ∈ Machine.namesPost J D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Proofs.leRet H stable sq branch no base sx entry

end SSA.Pool.UniformSwap.Contact
