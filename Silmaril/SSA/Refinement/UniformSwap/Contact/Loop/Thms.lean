module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Progress
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Criteria

/-!
# Uniformity of infinitely marked runs up to recurring public contact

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

/-- One-way semantic comparison of rounds suffices unless one
source start has unavoidable contacts at every large batch size.
No finite branching, fairness or syntactic derivation is required. -/
theorem infs_of_not_recurs (H : RunSquare M sem J J' sd c c' τ)
    (no : ¬ Recurs M sem J sd c τ)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q :=
  Proofs.infs_of_not_recurs H no hd hx st fit yes

/-- Enlarging the invariant preserves the obstruction. -/
theorem Recurs.mono {V : Set (A × Part 𝔸 W Fml)} (bad : Recurs M sem J sd c τ) (sub : J ⊆ V) :
    Recurs M sem V sd c τ :=
  Proofs.recurs_mono bad sub

/-- Krishnaswami’s guard already rules out the contact test. -/
theorem not_recurs_of_keepsNames (h : KeepsNames sd J τ) : ¬ Recurs M sem J sd c τ :=
  Proofs.not_recurs_of_keepsNames h

end SSA.Pool.UniformSwap.Contact
