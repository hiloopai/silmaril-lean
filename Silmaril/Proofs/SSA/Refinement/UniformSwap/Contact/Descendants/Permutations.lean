module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs
public import Silmaril.SSA.RunEffects.Equivariance.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Progress

/-!
# Test all fresh swaps at the original feedback input

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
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

namespace Descendants

namespace Proofs

variable (H : RunSquare M sem J J' sd c c' τ) {V D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {u : Tree (thrSigF 𝔸 Fml S).R Y}

include H in
/-- The comparisons all start at the *same* tree. Transport the
tail comparison by the first permutation. The reservation is fixed
as a set, and the owned part as an element. -/
private theorem product (ps : List (FinPerm 𝔸)) (valid : LeRet M sem V u u p)
    (ok : ∀ π ∈ ps, V.map π.toEmbedding = V ∧ π • p = p ∧ π⁻¹ = π ∧ LeRet M sem V u (π • u) p) :
    EquivRet M sem V u (ps.prod • u) p := by
  induction ps with
  | nil => simpa using (show EquivRet M sem V u u p from ⟨valid, valid⟩)
  | cons π ps ih =>
    obtain ⟨names, part, inv, first⟩ := ok π (by simp)
    have move {a b : Tree (thrSigF 𝔸 Fml S).R Y} (h : LeRet M sem V a b p) :
        LeRet M sem V (π • a) (π • b) p := by
      simpa only [names, part] using LeRet.perm h H.hW H.hE H.hsem π
    have rev := move first
    rw [show π • π • u = u from by simpa only [inv] using inv_smul_smul π u] at rev
    have last := ih (fun ρ h => ok ρ (List.mem_cons_of_mem _ h))
    rw [List.prod_cons, mul_smul]
    exact ⟨first.trans (move last.1), (move last.2).trans rev⟩

include H in
theorem canReplace {x : A} (base : sd ⊆ D) (mem : (x, p) ∈ J) (no : ¬ Separated M sem c τ D (x, p)) :
    Contact.Proofs.CanReplace M sem J c τ D (x, p) := by
  intro V hv
  obtain ⟨arg, part⟩ := Finset.union_subset_iff.mp hv
  obtain ⟨names, sx⟩ := Finset.union_subset_iff.mp arg
  let F := D ∪ supp (τ x) ∪ supp p
  let I := privateNames D τ x p
  have img := supp_subset (H.hτs.apply_of (base.trans names) (supports_iff_supp.mpr sx))
  have fv : F ⊆ V := Finset.union_subset (Finset.union_subset names img) part
  have iv : I ⊆ V := Finset.sdiff_subset.trans sx
  obtain ⟨R, ps, apart, _, fixes, hits, swaps⟩ := Contact.Proofs.probes V I iv
  have fixed : ∀ π ∈ ps, ∀ k ∈ F, π k = k := by
    intro π h k hk
    apply fixes π h k
    exact fun e => (Finset.mem_union.mp e).elim (fun m => (Finset.mem_sdiff.mp m).2 hk)
      (fun m => Finset.disjoint_left.mp apart m (fv hk))
  have sub : sd ⊆ F := base.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have vv : V ⊆ V ∪ R := Finset.subset_union_left
  have refl := LeR.refl (H.toUnifHypR.valid_dagger ((base.trans names).trans vv)
    (Machine.supports_ret_of_supp (sx.trans vv)) ⟨mem, part.trans vv⟩)
  have cmp : EquivRet M sem (V ∪ R) (Tree.dagger c x) (ps.prod • Tree.dagger c x) p := by
    apply product H ps refl
    intro π h
    have keep : (V ∪ R).map π.toEmbedding = V ∪ R := by
      apply Finset.eq_of_subset_of_card_le _ (by simp)
      rintro k hk
      obtain ⟨l, hl, eq⟩ := Finset.mem_map.mp hk
      by_contra outside
      have stay := fixes π h k (fun m => outside (Finset.union_subset_union_left iv m))
      exact outside (π.injective (eq.trans stay.symm) ▸ hl)
    have owned : π • p = p := smul_eq_of_fixes_supp fun k hk => fixed π h k (Finset.mem_union_right _ hk)
    refine ⟨keep, owned, ?_⟩
    rw [H.hcs.dagger π (fun k hk => fixed π h k (sub hk))]
    obtain ⟨i, hi, _, j, jr, rfl⟩ := swaps π h
    refine ⟨FinPerm.swap_inv _ _, ?_⟩
    by_contra fails
    have fresh : j ∉ D ∪ supp x ∪ supp (τ x) ∪ supp p := fun hit =>
      Finset.disjoint_left.mp apart jr (Finset.union_subset (Finset.union_subset arg img) part hit)
    exact no ⟨V ∪ R, i, j, hv.trans vv, Finset.mem_union_right _ jr, hi, fresh, fails⟩
  let π := ps.prod
  have fix : ∀ k ∈ F, π k = k := fun k hk =>
    Contact.Proofs.product_fixes_name ps k fun a ha => fixed a ha k hk
  have params : ∀ k ∈ sd, π k = k := fun k hk => fix k (sub hk)
  have owned : π • p = p := smul_eq_of_fixes_supp fun k hk => fix k (Finset.mem_union_right _ hk)
  have eq : τ (π • x) = τ x := (H.hτs π params x).symm.trans (smul_eq_of_fixes_supp fun k hk =>
    fix k (Finset.mem_union_left _ (Finset.mem_union_right _ hk)))
  rw [H.hcs.dagger π params] at cmp
  refine ⟨R, π • x, apart, ⟨owned ▸ H.stable π params x p mem, ?_⟩, eq, cmp⟩
  change supp (π • x) ⊆ D ∪ R ∪ supp (τ (π • x)) ∪ supp p
  rw [eq, supp_smul, show D ∪ R ∪ supp (τ x) ∪ supp p = F ∪ R by unfold F; ac_rfl]
  intro k hk
  obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hk
  by_cases pub : l ∈ F
  · exact Finset.mem_union_left _ (show π l ∈ F by rw [fix l pub]; exact pub)
  · exact Finset.mem_union_right _ (hits l (Finset.mem_sdiff.mpr ⟨hl, pub⟩))

end Proofs
end Descendants
end SSA.Pool.UniformSwap.Contact
