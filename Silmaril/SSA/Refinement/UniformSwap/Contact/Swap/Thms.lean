module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Swap.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Swap.Advance

/-!
# A single-name test for feedback under a one-way square

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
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

variable {x : A} {i j : 𝔸}

/-- Swapping these two atoms preserves the image, the invariant
and the support bound. Swapping them back is a private swap. -/
theorem swap_data (H : RunSquare M sem J J' sd c c' τ) (sub : sd ∪ supp x ⊆ D)
    (add : j ∈ D) (mem : (x, p) ∈ Machine.namesPost J D) (ok : PrivateSwap sd τ x p i j) :
    let y := FinPerm.swap i j • x
    τ y = τ x ∧ (y, p) ∈ Machine.namesPost J D ∧ supp y ⊆ D ∧ PrivateSwap sd τ y p j i :=
  Proofs.swap_data H sub add mem ok

/-- Comparing the source loop with itself at single private swaps
suffices for forward transfer. No bound on schedules, contacts,
descendants or branching of the pool is needed. -/
theorem infs_of_swapInvariant (H : RunSquare M sem J J' sd c c' τ)
    (same : SwapInvariant M sem J sd c τ)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q :=
  Proofs.infs_of_swapInvariant H same hd hx st fit yes

end SSA.Pool.UniformSwap.Contact
