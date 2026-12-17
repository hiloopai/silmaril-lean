module

public import Silmaril.SSA.VariantLoop.Defs
import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Thms

/-! # Selecting a supported family of uniform witnesses

Independent results for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.Pool.VariantLoop.Proofs
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {l k : S.LTy} {ι : Type}

open TotalBounds

variable {s D : Finset A} {K : PostL T l} {J : PostL T k}

/-- Two holding supports can be made disjoint outside the public names.
Uniformity gives the same upper tree at both, hence support by their intersection. -/
theorem supports_upper (hj : PostSupp s J) {x : I.lab k} (hx : (J x).Nonempty)
    {c b : T.Tr (I.lab l)}
    (hb : ∀ q ∈ J x, ∀ D, s ∪ supp x ⊆ D → supp q.1 ⊆ D → Bounds K D c b q) :
    Supports (↑(s ∪ supp x) : Set A) b := by
  obtain ⟨q, hq⟩ := hx
  let F := s ∪ supp x
  let B : Finset A := supp q.1
  obtain ⟨π, hf, hd⟩ := exists_fresh_perm (B \ F) F B Finset.sdiff_disjoint
  have hm := hj π (fun a ha => hf a (Finset.mem_union_left _ ha)) x q hq
  have eq : π • x = x := smul_eq_of_fixes_supp fun a ha => hf a (Finset.mem_union_right _ ha)
  rw [eq] at hm
  have hs := (hb q hq (F ∪ B) Finset.subset_union_left Finset.subset_union_right).1.valid'.sup
  have ht := (hb (π • q) hm (F ∪ supp (π • q.1)) Finset.subset_union_left Finset.subset_union_right).1.valid'.sup
  apply (hs.inter ht).mono
  intro a ha
  by_contra hn
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp ha
  have mem : π⁻¹ a ∈ B := mem_supp_smul.mp ((Finset.mem_union.mp h₂).resolve_left hn)
  have out : π⁻¹ a ∉ F := by
    intro hi
    have h := hf _ hi
    rw [FinPerm.apply_inv_self] at h
    exact hn (h.symm ▸ hi)
  exact Finset.disjoint_left.mp hd (mem_map_perm.mpr (Finset.mem_sdiff.mpr ⟨mem, out⟩))
    ((Finset.mem_union.mp h₁).resolve_left hn)

private theorem rename_bound (he : I.mach.Equivariant) (hk : PostSupp s K)
    {π : FinPerm A} (hf : ∀ a ∈ s, π a = a) {q : LPart A W T.Fml} {c b : T.Tr (I.lab l)}
    (h : Bounds K D c b q) :
    Bounds K (D.map π.toEmbedding) (π • c) (π • b) (π • q) := by
  have eqv := Model.mt_equivariant he
  refine ⟨LeRet.smul eqv T.sem_smul π h.1, fun m O ho => ?_⟩
  refine Machine.SafeDTotRev.smul eqv T.sem_smul T.lvl_smul π
    ?_ (fun _ _ _ hy => hy) (h.2 m O ho)
  exact fun _ _ y hy => ⟨hk π hf y.1 _ hy.1, hy.2⟩

/-- Make one choice per orbit of input values. Rigidity of an input
makes transport independent of the chosen permutation. -/
private theorem choose_orbits {X Y : Type} [Nominal A X] [MulAction (FinPerm A) Y]
    (R : X → Y → Prop)
    (rigid : Rigid A X)
    (ex : ∀ x, ∃ y, Supports (↑(s ∪ supp x) : Set A) y ∧ R x y)
    (act : ∀ π : FinPerm A, (∀ a ∈ s, π a = a) → ∀ x y, R x y → R (π • x) (π • y)) :
    ∃ b : X → Y, FunSupports (↑s : Set A) b ∧ ∀ x, R x (b x) := by
  classical
  let orb (x : X) : Set X := {z | ∃ π : FinPerm A, (∀ a ∈ s, π a = a) ∧ π • z = x}
  have nonempty (x : X) : (orb x).Nonempty := ⟨x, 1, fun _ _ => rfl, one_smul _ _⟩
  have shift (π : FinPerm A) (hp : ∀ a ∈ s, π a = a) (x : X) : orb x ⊆ orb (π • x) := by
    rintro z ⟨τ, ht, he⟩
    exact ⟨π * τ, fun a ha => by rw [FinPerm.mul_apply, ht a ha, hp a ha], by rw [mul_smul, he]⟩
  let rep (x : X) := (nonempty x).choose
  have same (π : FinPerm A) (hp : ∀ a ∈ s, π a = a) (x : X) : rep (π • x) = rep x := by
    have inv := shift π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hp a ha)) (π • x)
    rw [inv_smul_smul] at inv
    have e := Set.Subset.antisymm inv (shift π hp x)
    simp only [rep, e]
  have mem (x : X) : rep x ∈ orb x := (nonempty x).choose_spec
  choose τ ht he using mem
  choose f hs hr using ex
  refine ⟨fun x => τ x • f (rep x), ?_, fun x => ?_⟩
  · intro π hp x
    have eq := same π hp x
    let μ := (τ (π • x))⁻¹ * (π * τ x)
    have hf : μ • rep x = rep x := by
      simp only [μ, mul_smul, he x]
      exact (inv_smul_eq_iff.mpr (he (π • x)).symm).trans eq
    have hj : μ • f (rep x) = f (rep x) := by
      apply hs
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · simp only [μ, FinPerm.mul_apply, ht x a ha, hp a ha, FinPerm.inv_apply_of_fixes (ht (π • x) a ha)]
      · exact rigid μ (rep x) hf a ha
    simp only [μ, mul_smul] at hj
    change π • τ x • f (rep x) = τ (π • x) • f (rep (π • x))
    rw [eq]
    exact inv_smul_eq_iff.mp hj
  · have v := act _ (ht x) _ _ (hr (rep x))
    rwa [he] at v

theorem family (he : I.mach.Equivariant) (hk : PostSupp s K) (hj : PostSupp s J)
    {c : I.lab k → T.Tr (I.lab l)} (hc : FunSupports (↑s : Set A) c)
    (rigid : Rigid A (I.lab k))
    (h : ∀ x, Uniform K (s ∪ supp x) (c x) (J x)) :
    ∃ d : I.lab k → T.Tr (I.lab l), FunSupports (↑s : Set A) d ∧
      ∀ x q, q ∈ J x → ∀ D, s ∪ supp x ⊆ D → supp q.1 ⊆ D → Bounds K D (c x) (d x) q := by
  let R (x : I.lab k) (b : T.Tr (I.lab l)) :=
    ∀ q ∈ J x, ∀ D, s ∪ supp x ⊆ D → supp q.1 ⊆ D → Bounds K D (c x) b q
  apply choose_orbits R rigid
  · intro x
    by_cases ha : (J x).Nonempty
    · obtain ⟨b, hb⟩ := h x
      exact ⟨b, supports_upper hj ha hb, hb⟩
    · exact ⟨⊥, fun π _ => Tree.smul_bot π, fun q hq => (ha ⟨q, hq⟩).elim⟩
  · intro π hf x b hb q hq D hs hp
    have mem := hj π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hf a ha)) (π • x) q hq
    rw [inv_smul_smul] at mem
    let E := D.map π⁻¹.toEmbedding
    have know : s ∪ supp x ⊆ E := by
      intro a ha
      simp only [E, mem_map_perm, inv_inv]
      rcases Finset.mem_union.mp ha with ha | ha
      · rw [hf a ha]
        exact hs (Finset.mem_union_left _ ha)
      · exact hs (Finset.mem_union_right _ (mem_supp_smul.mpr (by rwa [FinPerm.inv_apply_self])))
    have own : supp (π⁻¹ • q).1 ⊆ E := by
      change supp (π⁻¹ • q.1) ⊆ D.map π⁻¹.toEmbedding
      rw [← map_supp]
      exact Finset.map_subset_map.mpr hp
    have res := rename_bound he hk hf (hb _ mem E know own)
    rwa [show E.map π.toEmbedding = D from FinPerm.map_inv_map π D, hc π hf x, smul_inv_smul] at res

end SSA.Pool.VariantLoop.Proofs
