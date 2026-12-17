module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.FreshWorld.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Progress
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Swap.Fresh
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.FreshWorld.Carry

/-!
# A one-directional fresh-name test suffices for arbitrary feedback

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact.FreshWorld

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

variable {p : Part 𝔸 W Fml} {D : Finset 𝔸}

namespace Proofs

variable (H : RunSquare M sem J J' sd c c' τ)
  (back : ∀ D x p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) →
    (x, p) ∈ Machine.namesPost J D → LeRet M sem D (c' (τ x)) (Tree.bind (c x) (Tree.rmap τ)) p)
  (no : ¬ Obstruction M sem J sd c τ)
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {q : E.Q} {a : A}

include H back no in
theorem infs {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  apply Contact.Proofs.infs_of_carried H _ hd hx st fit yes
  intro v _ ctx n
  refine ⟨n, le_rfl, ?_⟩
  rintro ⟨x, r⟩ mem _ V names
  obtain ⟨arg, part⟩ := Finset.union_subset_iff.mp names
  obtain ⟨sub, sx⟩ := Finset.union_subset_iff.mp arg
  have base := Finset.subset_union_left.trans ctx.bound
  let F := ctx.names ∪ supp (τ x) ∪ supp r
  have img := supp_subset (H.hτs.apply_of (base.trans sub) (supports_iff_supp.mpr sx))
  have incl : F ⊆ V := Finset.union_subset (Finset.union_subset sub img) part
  let C := fun D U x y => Contact.Proofs.Carries M sem ctx.names D U (Tree.dagger c x) (Tree.dagger c y) r
  have id (D x) : C D D x x := by
    intro E _ σ t q _ _ _ ht k safe win
    rw [Cfg.setThr_self ht]
    exact ⟨k, safe, win⟩
  have chain (D U W x y z) (h : C D U x y) (g : C U W y z) : C D W x z := by
    intro E _ σ t q n tid tok ht k safe win
    obtain ⟨known, good, next⟩ := h n tid tok ht k safe win
    have last := g (σ := σ.setThr t (Tree.dagger c y) r) n tid tok (FMap.val_insert_self _ _ _) known good next
    rwa [Cfg.setThr_setThr] at last
  obtain ⟨R, y, apart, eq, inv, sy, cmp⟩ := Contact.Proofs.freshen_by H C
    (fun D x _ _ => id D x) (fun D U W x y z _ => chain D U W x y z)
    (fun _ _ _ _ => carry H back no base) (supp x)
    (Finset.union_subset_union_left (Finset.union_subset_union_left base))
    Finset.subset_union_right incl sx mem (Finset.subset_union_left.trans Finset.subset_union_left)
  refine ⟨R, y, apart, ⟨inv, ?_⟩, eq, cmp⟩
  change supp y ⊆ ctx.names ∪ R ∪ supp (τ y) ∪ supp r
  rw [eq, show ctx.names ∪ R ∪ supp (τ x) ∪ supp r = F ∪ R by unfold F; ac_rfl]
  exact sy

end Proofs
end SSA.Pool.UniformSwap.Contact.FreshWorld
