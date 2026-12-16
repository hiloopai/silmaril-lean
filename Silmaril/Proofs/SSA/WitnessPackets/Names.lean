module

public import Silmaril.SSA.WitnessPackets.Names.Defs
import Silmaril.SSA.RecordBasis.Thms
import Silmaril.Proofs.SSA.WitnessPackets.Basis

/-! A name for each distinct missing name, for *any* standard argument sort. -/

public noncomputable section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std RecordSaturation SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

-- The key z is a renamed copy of x. The packet records the inverse
-- permutation only where it is needed to decode z.
private def stores (γ : (model N).env Γ) (z x : (model N).ty A) (p : Heap N) : Prop :=
  p.dom = supp (𝔸 := N) z \ supp γ ∧ Disjoint p.dom (supp x) ∧
    ∃ ρ : FinPerm N, (∀ a ∈ supp γ, ρ a = a) ∧ x = ρ • z ∧
      ∀ k ∈ p.dom, p.val k = some (.name (ρ k))

private theorem stores_smul {γ : (model N).env Γ} {z x : (model N).ty A}
    {p : Heap N} (π : FinPerm N) (s : stores γ z x p) : stores (π • γ) (π • z) (π • x) (π • p) := by
  obtain ⟨dom, hd, ρ, fix, eq, read⟩ := s
  refine ⟨?_, ?_, π * ρ * π⁻¹, ?_, ?_, ?_⟩
  · rw [Heap.smul_dom, dom, Finset.map_sdiff, map_supp, map_supp]
  · rw [Heap.smul_dom, ← map_supp]
    exact (Finset.disjoint_map _).mpr hd
  · intro k hk
    change π (ρ (π⁻¹ k)) = k
    rw [fix _ (mem_supp_smul.mp hk)]
    simp
  · rw [eq, mul_smul, mul_smul, inv_smul_smul]
  · intro k hk
    rw [Heap.smul_dom, mem_map_perm] at hk
    rw [Heap.smul_val, read _ hk]
    rfl

private def names : Assn (model N) (A :: A :: Γ) where
  sat δ := {p | stores δ.1.1 δ.1.2 δ.2 p}
  smul_mem π _ _ h := stores_smul π h

private theorem determinate (δ : (model N).env (A :: Γ)) :
    ((names (Γ := Γ) (A := A)).fam δ).Determinate := by
  obtain ⟨γ, z⟩ := δ
  rintro w a p b q x y j l ⟨d, _, π, f, e, v⟩ ⟨d', _, ρ, g, e', v'⟩
  have dom := d.trans d'.symm
  have same : ∀ k ∈ p.dom, π k = ρ k := by
    intro k hk
    have h := Heap.join_val (join_comm j) (v k hk)
    have h' := Heap.join_val (join_comm l) (v' k (dom ▸ hk))
    exact Val.name.inj (Option.some.inj (h.symm.trans h'))
  constructor
  · refine e.trans (Eq.trans ?_ e'.symm)
    apply smul_eq_of_eqOn_supp
    intro k hk
    by_cases hg : k ∈ supp (𝔸 := N) γ
    · exact (f k hg).trans (g k hg).symm
    · exact same k (d.symm ▸ Finset.mem_sdiff.mpr ⟨hk, hg⟩)
  · have eq : p = q := by
      apply Heap.ext_val
      funext k
      by_cases hk : k ∈ p.dom
      · rw [v k hk, v' k (dom ▸ hk), same k hk]
      · rw [Heap.val_eq_none hk, Heap.val_eq_none (dom ▸ hk)]
    exact join_cancel (eq ▸ j) l

private def pointers (K : Finset N) (ρ : FinPerm N) : Heap N where
  dom := K
  val k := if k ∈ K then some (.name (ρ k)) else none
  hdom k := by by_cases h : k ∈ K <;> simp [h]

theorem unoccupied {Z : sig.Ty} (q : Packet N Γ A Z)
    (γ : (model N).env Γ) (x : (model N).ty A) (F : Finset N) :
    ∃ z p, p ∈ q.store.sat ((γ, z), x) ∧ Disjoint p.dom F := by
  obtain ⟨z, p, h, _, j⟩ := q.available (γ, x) (pointers F 1)
  exact ⟨z, p, h, j.1.symm⟩

private theorem available : (swap (names (N := N) (Γ := Γ) (A := A))).Avail := by
  rintro ⟨γ, x⟩ w
  let U := supp (𝔸 := N) x \ supp γ
  obtain ⟨π, fix, hd⟩ := exists_fresh_perm U (supp γ) (supp x ∪ w.dom)
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
  let K := U.map π.toEmbedding
  let p := pointers K π⁻¹
  have dom : K = supp (π • x) \ supp γ := by
    rw [show K = (supp x \ supp γ).map π.toEmbedding from rfl, Finset.map_sdiff, map_supp,
      map_supp, smul_eq_of_fixes_supp fix]
  have g : ∀ k ∈ supp (𝔸 := N) γ, π⁻¹ k = k := by
    intro k hk
    simpa using congrArg (fun a => π⁻¹ a) (fix k hk).symm
  refine ⟨π • x, p, ⟨dom, hd.mono_right Finset.subset_union_left, π⁻¹, g, ?_, ?_⟩,
    Heap.union w p, (hd.mono_right Finset.subset_union_right).symm, rfl⟩
  · exact (inv_smul_smul π x).symm
  · intro k hk
    exact ite_eq_left hk

variable {P : Assn (model N) (A :: Y :: Γ)}

private theorem covers_at {γ : (model N).env Γ} {x z : (model N).ty A} {p w t : Heap N}
    (h : ∀ v ∈ (RecordBasis.basis (hidden P)).sat (γ, x), Supplies P γ x v)
    (hw : w ∈ (hidden P).sat (γ, x)) (store : stores γ z x p) (j : Join p w t) :
    ∃ y, supp (𝔸 := N) z ⊆ supp (γ, y) ∧ w ∈ (P.star .top).sat ((γ, y), x) := by
  obtain ⟨dom, dx, ρ, fix, eq, _⟩ := store
  have size : p.dom.card = missing γ x := by
    rw [← Finset.card_map ρ.toEmbedding, dom, Finset.map_sdiff, map_supp, map_supp,
      smul_eq_of_fixes_supp fix, ← eq]
    rfl
  have fresh : Disjoint p.dom (supp (γ, x) ∪ w.dom) := by
    rw [supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, dx⟩, j.1⟩
    rw [dom]
    exact Finset.disjoint_left.mpr fun _ hk => (Finset.mem_sdiff.mp hk).2
  obtain ⟨y, keys, hy⟩ := extend h hw p.dom size fresh
  refine ⟨y, ?_, hy⟩
  rw [supp_prod]
  intro k hk
  by_cases hg : k ∈ supp (𝔸 := N) γ
  · exact Finset.mem_union_left _ hg
  · exact Finset.mem_union_right _ (keys (dom.symm ▸ Finset.mem_sdiff.mpr ⟨hk, hg⟩))

-- Both routes use the same key sort. The direct route depends only
-- on the orbit of (γ,x), so the reader can recognize it from (γ,z).
private def direct (P : Assn (model N) (A :: Y :: Γ)) (δ : (model N).env (A :: Γ)) : Prop :=
  (RecordBasis.basis (hidden P)).sat δ ⊆ (hidden (visible P)).sat δ

private theorem direct_smul (π : FinPerm N) (δ : (model N).env (A :: Γ)) :
    direct P (π • δ) ↔ direct P δ := by
  have back (ρ : FinPerm N) (η : (model N).env (A :: Γ)) : direct P (ρ • η) → direct P η :=
    fun h w hw => (Assn.mem_smul_iff _ ρ η w).mp (h ((RecordBasis.basis (hidden P)).smul_mem ρ η w hw))
  exact ⟨back π δ, fun h => back π⁻¹ (π • δ) (by rwa [inv_smul_smul])⟩

private theorem direct_key {γ : (model N).env Γ} {x z : (model N).ty A}
    {p : Heap N} (h : stores γ z x p) : direct P (γ, x) ↔ direct P (γ, z) := by
  obtain ⟨_, _, ρ, fix, e, _⟩ := h
  have eq : ρ • (γ, z) = (γ, x) := Prod.ext (smul_eq_of_fixes_supp fix) e.symm
  rw [← eq]
  exact direct_smul ρ _

private def mixed (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: A :: Γ) where
  sat δ := {p | (direct P δ.1 ∧ δ.2 = δ.1.2 ∧ p = emp) ∨
    (¬ direct P δ.1 ∧ stores δ.1.1 δ.1.2 δ.2 p)}
  smul_mem π δ p h := by
    rcases h with ⟨vis, e, rfl⟩ | ⟨n, s⟩
    · exact .inl ⟨(direct_smul π _).mpr vis, congrArg (π • ·) e, NomSepAlg.smul_emp π⟩
    · exact .inr ⟨fun v => n ((direct_smul π _).mp v), stores_smul π s⟩

private theorem mixed_available : (swap (mixed P)).Avail := by
  rintro ⟨γ, x⟩ w
  by_cases vis : direct P (γ, x)
  · exact ⟨x, emp, .inl ⟨vis, rfl, rfl⟩, w, join_emp w⟩
  obtain ⟨z, p, hp, t, j⟩ := available (N := N) (Γ := Γ) (A := A) (γ, x) w
  exact ⟨z, p, .inr ⟨fun v => vis ((direct_key hp).mpr v), hp⟩, t, j⟩

private theorem mixed_determinate (δ : (model N).env (A :: Γ)) : ((mixed P).fam δ).Determinate := by
  rintro w a p b q x y j k (⟨h, e, rfl⟩ | ⟨n, s⟩) (⟨h', e', rfl⟩ | ⟨n', s'⟩)
  · exact ⟨e.trans e'.symm, join_cancel j k⟩
  · exact (n' h).elim
  · exact (n h').elim
  · exact determinate δ j k s s'

theorem packet_of_basis (h : InputCover P) : ∃ q : Packet N Γ A A, q.Covers P := by
  refine ⟨⟨mixed P, mixed_available, mixed_determinate⟩, ?_⟩
  rintro γ x w hw z p t (⟨v, e, _⟩ | ⟨n, s⟩) j
  · change x = z at e
    subst z
    obtain ⟨b, f, hb, _, g⟩ := RecordBasis.basis_covers (hidden P) _ hw
    obtain ⟨y, hy, visible⟩ := v hb
    exact ⟨y, visible, b, f, hy, trivial, g⟩
  · exact covers_at ((h γ x).resolve_left (fun vis => n ((direct_key s).mp vis))) hw s j

end SSA.WitnessPackets.Proofs
