module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Marks
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Divergence

/-!
# Forward feedback and one-name tests

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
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

namespace Proofs

theorem forward (H : Square M sem J J' sd c c' τ) (h : NoIsolation M sem J sd c τ)
    {x : A} {p : Part 𝔸 W Fml} {D : Finset 𝔸} (hx : (x, p) ∈ J) (hd : sd ∪ supp x ∪ supp p ⊆ D) :
    LeRev M sem D (Tree.dagger c x) (Tree.dagger c' (τ x)) p := by
  obtain ⟨⟨base, entry⟩, part⟩ := (Finset.union_subset_iff.trans
    (and_congr Finset.union_subset_iff Iff.rfl)).mp hd
  have sx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (supports_iff_supp.mpr entry)
  have sy := supports_ret_image H.hτs base sx
  have mx : (x, p) ∈ Machine.namesPost J D := ⟨hx, part⟩
  have my := H.hτJ D x p mx
  have fin := showsFin_unifRev H.toUnifHypRev H.round base sx mx
  refine ⟨Machine.SafeDRev.dagger H.hcs H.hc base sx mx, Machine.SafeDRev.dagger H.hcs' H.hc' base sy my,
    fin.ends, fin.covers, ?_, ?_⟩
  · intro E act U q t T o inc st _ fit
    exact divAt_loop H h (base.trans inc) (sx.mono (Finset.coe_subset.mpr inc))
      (sy.mono (Finset.coe_subset.mpr inc)) rfl (H.hJ _ _ inc mx) (H.hJ' _ _ inc my) st fit
  · intro E act U q t T o inc st _ fit
    exact infs_loop H h (base.trans inc) (sx.mono (Finset.coe_subset.mpr inc))
      (sy.mono (Finset.coe_subset.mpr inc)) rfl (H.hJ _ _ inc mx) (H.hJ' _ _ inc my) st fit

theorem swaps_of_equiv (H : Square M sem J J' sd c c' τ)
    (eq : ∀ x p, (x, p) ∈ J → ∀ D : Finset 𝔸, sd ∪ supp x ∪ supp p ⊆ D →
      EquivRev M sem D (Tree.dagger c x) (Tree.dagger c' (τ x)) p) : Swaps M sem J sd c τ := by
  intro x p hx D hd a _ ha b hb
  obtain ⟨hy, e, names⟩ := H.swap_entry hx hd ha hb
  have sub := hd.trans (Finset.subset_insert b D)
  obtain ⟨⟨base, sx⟩, part⟩ := (Finset.union_subset_iff.trans
    (and_congr Finset.union_subset_iff Iff.rfl)).mp sub
  have sy := names.trans (Finset.insert_subset (Finset.mem_insert_self b D)
    ((Finset.erase_subset a _).trans sx))
  have right := (eq _ p hy _ (Finset.union_subset (Finset.union_subset base sy) part)).2
  rw [e] at right
  exact (eq x p hx _ sub).1.trans right

end Proofs

end SSA.Pool.UniformSwap
