module

public import Silmaril.SSA.Refinement.UniformSwap.Checkpoint.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Endpoint

/-!
# Moving private names without changing the surrounding pool

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

/-- Freshen the whole input, but apply only the renaming relevant
to the continuation to the surroundings. -/
private theorem split_perm (I C P F V : Finset 𝔸) (shared : C ∩ P ⊆ F) :
    ∃ π ρ : FinPerm 𝔸, (∀ i ∈ F, π i = i) ∧ (∀ i ∈ F ∪ P, ρ i = i) ∧
      (∀ i ∈ C, π i = ρ i) ∧ Disjoint ((I \ F).map π.toEmbedding) V := by
  obtain ⟨π, fixes, apart⟩ := exists_fresh_perm ((I ∪ C) \ F) F (V ∪ F ∪ P)
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
  obtain ⟨ρ, acts, outside⟩ := exists_perm_extend (C \ F) π π.injective.injOn
  have fix : ∀ i ∈ F ∪ P, ρ i = i := by
    intro i hi
    apply outside i
    · intro hi'
      obtain ⟨hc, hf⟩ := Finset.mem_sdiff.mp hi'
      exact hf ((Finset.mem_union.mp hi).elim id fun hp => shared (Finset.mem_inter.mpr ⟨hc, hp⟩))
    · intro j hj eq
      apply Finset.disjoint_left.mp apart
        (Finset.mem_map.mpr ⟨j, Finset.sdiff_subset_sdiff_left F Finset.subset_union_right hj, eq⟩)
      exact Finset.union_subset_union_left Finset.subset_union_right hi
  refine ⟨π, ρ, fixes, fix, ?_, ?_⟩
  · intro i hi
    by_cases hf : i ∈ F
    · exact (fixes i hf).trans (fix i (Finset.mem_union_left _ hf)).symm
    · exact (acts i (Finset.mem_sdiff.mpr ⟨hi, hf⟩)).symm
  · exact apart.mono (Finset.map_subset_map.mpr (Finset.sdiff_subset_sdiff_left F Finset.subset_union_left))
      (Finset.subset_union_left.trans Finset.subset_union_left)

theorem separated_entry (H : Square M sem J J' sd c c' τ)
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {e : Q}
    {v : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : A} {r : Part 𝔸 W Fml}
    (base : sd ⊆ D) (mem : (x, r) ∈ J)
    (sep : Separated (D ∪ supp (τ x) ∪ supp r) (Tree.dagger c x) v t e)
    (V : Finset 𝔸) :
    ∃ R : Finset 𝔸, ∃ y, ∃ ρ : FinPerm 𝔸, Disjoint R V ∧
      (y, r) ∈ J ∧ τ y = τ x ∧ supp y ⊆ D ∪ R ∪ supp (τ x) ∪ supp r ∧
      (∀ i ∈ D, ρ i = i) ∧ ρ • r = r ∧ ρ • v.dropOut t = v.dropOut t ∧
      ρ • e = e ∧ ρ • Tree.dagger c x = Tree.dagger c y := by
  obtain ⟨C, P, next, residual, state, shared⟩ := sep
  let F := D ∪ supp (τ x) ∪ supp r
  obtain ⟨π, ρ, fixes, keep, same, apart⟩ := split_perm (supp x) C P F V shared
  let R := ((supp x \ F).map π.toEmbedding)
  have df : D ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have ps : ∀ i ∈ sd, π i = i := fun i hi => fixes i (df (base hi))
  have pr : π • r = r := smul_eq_of_fixes_supp fun i hi => fixes i (Finset.mem_union_right _ hi)
  have py : π • τ x = τ x := smul_eq_of_fixes_supp fun i hi =>
    fixes i (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have rk : ∀ i ∈ P, ρ i = i := fun i hi => keep i (Finset.mem_union_right _ hi)
  refine ⟨R, π • x, ρ, apart, pr ▸ H.stable π ps x r mem, (H.hτs π ps x).symm.trans py, ?_,
    fun i hi => keep i (Finset.mem_union_left _ (df hi)),
    smul_eq_of_fixes_supp fun i hi => keep i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)),
    residual ρ rk, state ρ rk, (next.smul_eq_of_eqOn same).symm.trans (H.hcs.dagger π ps x)⟩
  rw [supp_smul]
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  change π j ∈ _
  by_cases h : j ∈ F
  · rw [fixes j h]
    exact Finset.union_subset_union_left (Finset.union_subset_union_left Finset.subset_union_left) h
  · have m : π j ∈ R := Finset.mem_map.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj, h⟩, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ m))

/-- Renaming the post-resumption state affects only the resumed tree.
Uniqueness of the side product fixes the new peer part. -/
theorem next_smul {ρ : FinPerm 𝔸} {u u' : Tree (thrSigF 𝔸 Fml S).R Y}
    {v : GState S E A} {r g : Part 𝔸 W Fml} {i : Bool} {U V : Finset 𝔸}
    (en : E.Named D) (fix : ∀ j ∈ D, ρ j = j) (id : t ∈ D) (rp : ρ • r = r)
    (res : ρ • v.2.1.dropOut t = v.2.1.dropOut t) (peer : ρ • v.2.2.1 = v.2.2.1)
    (tree : ρ • u = u')
    (side : ∀ w, let y := (v.2.2.1.1.setThr t w r).putTok t (v.2.1.tok.val t)
      BigJoin (y.part (E.part v.2.2.1.2.2)) y.slots g) :
    (V, ρ • (next v U i t r g u).2.1, (ρ • (next v U i t r g u).2.2.1, v.2.2.2 || i)) =
      next v V i t r g u' := by
  have ti := fix t id
  have tok : ρ • v.2.1.tok.val t = v.2.1.tok.val t := by
    change ρ • (v.2.1.dropOut t).tok.val t = _
    rw [Cfg.smul_tok_val, res, ti]
    rfl
  have pool : ρ • v.2.2.1.1 = v.2.2.1.1 := congrArg Prod.fst peer
  have state : ρ • v.2.2.1.2.2 = v.2.2.1.2.2 := congrArg (·.2.2) peer
  let parent (w : Tree (thrSigF 𝔸 Fml S).R Y) := (v.2.2.1.1.setThr t w r).putTok t (v.2.1.tok.val t)
  have acted : ρ • parent u = parent u' := by
    unfold parent
    rw [Cfg.smul_putTok, Cfg.smul_setThr, tree, pool, ti, rp, tok]
  have sg : ρ • g = g := by
    have h := Cfg.prod_smul ρ (side u)
    rw [← Cfg.slots_smul, ← en.part ρ fix, state] at h
    change BigJoin ((ρ • parent u).part _) (ρ • parent u).slots (ρ • g) at h
    rw [acted] at h
    exact h.func (side u')
  have active : ρ • (v.2.1.dropOut t).dropTok t = (v.2.1.dropOut t).dropTok t := by
    rw [Cfg.smul_dropTok, res, ti]
  exact Prod.ext rfl (Prod.ext active (Prod.ext (Prod.ext acted (Prod.ext sg state)) rfl))

end Proofs

end SSA.Pool.UniformSwap
