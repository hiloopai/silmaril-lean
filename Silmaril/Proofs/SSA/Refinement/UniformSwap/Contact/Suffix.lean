module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Prefix
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Probes

/-!
# Replay the same marked suffix after a private change of input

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

namespace Proofs
open UniformSwap.Proofs

variable {v z : GState S E A} {i : Bool} {x : A} {r g : Part 𝔸 W Fml} {U : Finset 𝔸}
  (H : Square M sem J J' sd c c' τ)

include H in
/-- There is a guess using only the register, image, part and
fresh probes. The residual pool is unchanged, even if it still
uses the discarded names. -/
theorem guess_suffix (en : (E.loop M sem c fun _ => False).Named D)
    (known : Known (E.loop M sem c fun _ => False) z.1 z.2.1 z.2.2)
    (params : sd ⊆ D) (id : t ∈ D) (du : D ⊆ U) (uz : U ⊆ z.1)
    (peer : Supports (↑U : Set 𝔸) v.2.2.1) (tok : supp (v.2.1.tok.val t) ⊆ D)
    (part : supp g ⊆ U ∪ supp r)
    (eqz : z = next v z.1 i t r g (Tree.dagger c x)) (mem : (x, r) ∈ J)
    (sx : supp x ⊆ z.1) (sr : supp r ⊆ z.1)
    (supply : ∀ k ∈ supp x, k ∉ U ∪ supp (τ x) ∪ supp r → ∀ V : Finset 𝔸, z.1 ⊆ V →
      ∃ j ∉ V, ¬ BeforeForget M sem (E.loop M sem c fun _ => False) (FinPerm.swap k j) (insert j z.1, z.2))
    (tail : (sys M sem (E.loop M sem c fun _ => False)).Inf z) :
    ∃ R y, Disjoint R z.1 ∧ (y, r) ∈ Allowed J (U ∪ R) τ ∧ τ y = τ x ∧
      (sys M sem (E.loop M sem c fun _ => False)).Inf (next v (z.1 ∪ R) i t r g (Tree.dagger c y)) := by
  let L := E.loop M sem c fun _ => False
  let F := U ∪ supp (τ x) ∪ supp r
  let I := supp x \ F
  have sy : supp (τ x) ⊆ z.1 := supp_subset (H.hτs.apply_of ((params.trans du).trans uz)
    (supports_iff_supp.mpr sx))
  have fz : F ⊆ z.1 := Finset.union_subset (Finset.union_subset uz sy) sr
  have uf : U ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have df := du.trans uf
  have gf : supp g ⊆ F := part.trans (Finset.union_subset uf Finset.subset_union_right)
  obtain ⟨R, ps, apart, comm, fixes, hits, safe⟩ := probes (s := z) (E := L) I
    (Finset.sdiff_subset.trans sx) (fun k hk => supply k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2)
  have each : ∀ π ∈ ps, ∀ k ∈ F, π k = k := by
    intro π hp k hk
    apply fixes π hp k
    exact fun h => (Finset.mem_union.mp h).elim (fun h => (Finset.mem_sdiff.mp h).2 hk)
      (fun h => Finset.disjoint_left.mp apart h (fz hk))
  let π := ps.prod
  have fix : ∀ k ∈ F, π k = k := fun k hk => product_fixes_name ps k fun a ha => each a ha k hk
  have base : ∀ k ∈ sd, π k = k := fun k hk => fix k (df (params hk))
  have hr : π • r = r := smul_eq_of_fixes_supp fun k hk => fix k (Finset.mem_union_right _ hk)
  have hy : τ (π • x) = τ x := (H.hτs π base x).symm.trans (smul_eq_of_fixes_supp fun k hk =>
    fix k (Finset.mem_union_left _ (Finset.mem_union_right _ hk)))
  have allow : (π • x, r) ∈ Allowed J (U ∪ R) τ := by
    refine ⟨hr ▸ H.stable π base x r mem, ?_⟩
    change supp (π • x) ⊆ U ∪ R ∪ supp (τ (π • x)) ∪ supp r
    rw [hy, supp_smul, show U ∪ R ∪ supp (τ x) ∪ supp r = F ∪ R by unfold F; ac_rfl]
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    by_cases h : j ∈ F
    · exact Finset.mem_union_left _ (show π j ∈ F by rw [fix j h]; exact h)
    · exact Finset.mem_union_right _ (hits j (Finset.mem_sdiff.mpr ⟨hj, h⟩))
  refine ⟨R, π • x, apart, allow, hy, ?_⟩
  have padded : Infs M sem L (z.1 ∪ R) z.2.1 z.2.2 := by
    have := catch_inf H.hW H.hE H.hsem en (Dp := z.1 ∪ R) (du.trans uz) known (π := 1) (fun _ _ => rfl) tail
    simp only [one_smul] at this
    exact this
  have gp : L.part z.2.2 = g := by rw [eqz]; rfl
  have win := infs_peer en H.hE H.hsem ps comm (fun ρ h k hk => each ρ h k (df hk))
    (fun ρ h k hk => fixes ρ h k fun m => hk (Finset.union_subset_union_left (Finset.sdiff_subset.trans sx) m))
    (fun ρ h => gp.symm ▸ smul_eq_of_fixes_supp (fun k hk => each ρ h k (gf hk))) safe padded
  have ti := fix t (df id)
  have ho : π • v.2.1.tok.val t = v.2.1.tok.val t := smul_eq_of_fixes_supp fun k hk => fix k (df (tok hk))
  have pg : π • g = g := smul_eq_of_fixes_supp fun k hk => fix k (gf hk)
  have hp := peer π (fun k hk => fix k (uf hk))
  have pool : π • v.2.2.1.1 = v.2.2.1.1 := congrArg Prod.fst hp
  have state : π • v.2.2.1.2.2 = v.2.2.1.2.2 := congrArg (·.2.2) hp
  have tree := H.hcs.dagger π base x
  have eq : (z.1 ∪ R, z.2.1, (π • z.2.2.1, z.2.2.2)) = next v (z.1 ∪ R) i t r g (Tree.dagger c (π • x)) := by
    rw [eqz]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext pg state)) rfl))
    change π • ((v.2.2.1.1.setThr t (Tree.dagger c x) r).putTok t (v.2.1.tok.val t)) = _
    rw [Cfg.smul_putTok, Cfg.smul_setThr, ti, hr, ho, tree, pool]
  rw [← eq]
  exact win

end Proofs
end SSA.Pool.UniformSwap.Contact
