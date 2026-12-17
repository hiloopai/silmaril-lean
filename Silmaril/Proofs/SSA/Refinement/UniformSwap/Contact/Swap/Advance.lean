module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Swap.Fresh
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Progress

/-!
# Reconstruct a continuation from single-name comparisons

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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

variable (H : RunSquare M sem J J' sd c c' τ) (same : SwapInvariant M sem J sd c τ)

include H same in
theorem infs_of_swapInvariant
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  apply infs_of_resolved H _ hd hx st fit yes
  intro v _ ctx n
  refine ⟨n, le_rfl, ?_⟩
  rintro ⟨x, r⟩ mem _ V names
  obtain ⟨a, sr⟩ := Finset.union_subset_iff.mp names
  obtain ⟨known, sx⟩ := Finset.union_subset_iff.mp a
  have base := (Finset.subset_union_left.trans ctx.bound).trans known
  let F := ctx.names ∪ supp (τ x) ∪ supp r
  have img := supp_subset (H.hτs.apply_of base (supports_iff_supp.mpr sx))
  have incl : F ⊆ V := Finset.union_subset (Finset.union_subset known img) sr
  obtain ⟨R, y, apart, eq, inv, sy, cmp⟩ := freshen H same (supp x)
    (Finset.union_subset_union_left (Finset.union_subset_union_left (Finset.subset_union_left.trans ctx.bound)))
    Finset.subset_union_right incl sx mem
  refine ⟨R, y, apart, ⟨inv, ?_⟩, eq, cmp _ subset_rfl⟩
  change supp y ⊆ ctx.names ∪ R ∪ supp (τ y) ∪ supp r
  rw [eq, show ctx.names ∪ R ∪ supp (τ x) ∪ supp r = F ∪ R by unfold F; ac_rfl]
  exact sy

end Proofs
end SSA.Pool.UniformSwap.Contact
