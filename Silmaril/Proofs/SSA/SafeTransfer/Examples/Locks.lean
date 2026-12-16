module

public import Silmaril.SSA.SafeTransfer.Examples.Defs
import Silmaril.SSA.Krishnaswami.Thread.Held.Thms
import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms

public section

namespace SSA.Machine.SafeTransfer.Examples

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Proofs.machine_equivariant : (machine 𝔸).Equivariant := by
  intro π a w
  change some (Set.range fun b : 𝔸 => Res.mk ∅ (b, π • w)) =
    some ((π • ·) '' Set.range fun b : 𝔸 => Res.mk ∅ (b, w))
  congr 1
  ext o
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨π⁻¹ b, rfl⟩, ?_⟩
    dsimp only
    rw [Res.smul_mk, Finset.map_empty]
    change Res.mk ∅ (π (π⁻¹ b), π • w) = _
    rw [FinPerm.apply_inv_self]
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    refine ⟨π b, ?_⟩
    dsimp only
    rw [Res.smul_mk, Finset.map_empty]
    rfl

omit [Infinite 𝔸] in
theorem Proofs.lockTree_supported (D : Finset 𝔸) : Supports (↑D : Set 𝔸) (lockTree 𝔸) := by
  intro π _
  unfold lockTree
  rw [Tree.smul_node_mk (X := 𝔸) (S := thrSig 𝔸 (sig 𝔸)) π (.inr .newlock) () Tree.ret]
  congr 1
  funext ℓ
  change 𝔸 at ℓ
  exact (Tree.smul_ret (S := thrSig 𝔸 (sig 𝔸)) π (π⁻¹ ℓ)).trans
    (congrArg Tree.ret (FinPerm.apply_inv_self π ℓ))

theorem Proofs.otherName_supported (D : Finset 𝔸) : Supports (↑D : Set 𝔸) (otherName 𝔸) := by
  refine supports_set ?_
  rintro π _ ⟨ℓ, p⟩ ⟨a, ha, hne⟩
  refine ⟨π a, ?_, fun e => hne (π.toEmbedding.injective e)⟩
  change π a ∈ supp (π • p)
  rw [← map_supp]
  exact Finset.mem_map.mpr ⟨a, ha, rfl⟩

theorem Proofs.lock_with_extra_name (a : 𝔸) (tot : Prop) :
    (machine 𝔸).SafeTot tot (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) {a} (lockTree 𝔸) emp ⊤ ∅ := by
  refine safeTot_newlock (Rf := Sum.inl a) (Proofs.lockTree_supported {a}) ?_
    (pR := emp) rfl (join_emp _) (fun _ => noHeld_emp) ?_
  · rw [supp_inl, supp_name]
  · intro ℓ hℓ p' hj
    obtain rfl := join_func hj (join_comm (join_emp _))
    refine safeTot_ret (fun π hπ => ?_) ⟨a, ?_, fun e => hℓ (e ▸ Finset.mem_singleton_self a)⟩
    · rw [Tree.smul_ret]
      exact congrArg Tree.ret (hπ ℓ (Finset.mem_insert_self _ _))
    · rw [supp_cell]
      change a ∈ insert ℓ (supp (Sum.inl a : 𝔸 ⊕ Unit))
      rw [supp_inl, supp_name]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a)

theorem Proofs.lock_without_extra_name (tot : Prop) :
    ¬ (machine 𝔸).SafeT tot (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) ∅ (lockTree 𝔸) emp ⊤ ∅ := by
  intro hs
  have hn := hs.names FMap.w1 (by rw [NomSepAlg.supp_emp])
  obtain ⟨φ, pR, p₀, _, hm, hj, _, h⟩ := hn.unfold.newlock Tree.ret rfl
  change pR = emp at hm
  subst pR
  obtain rfl := join_func (join_emp p₀) (join_comm hj)
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have he := (h ℓ hℓ _ (join_comm (join_emp _))).unfold.ret ℓ rfl
  obtain ⟨⟨a, ha, hne⟩, hk⟩ := he
  exact hne (Finset.mem_singleton.mp (hk ha))

theorem Proofs.emptySem_equivariant (π : FinPerm 𝔸) (φ : 𝔸 ⊕ Unit)
    (p : Part 𝔸 (World 𝔸) (𝔸 ⊕ Unit)) (hp : p ∈ emptySem 𝔸 φ) :
    π • p ∈ emptySem 𝔸 (π • φ) := by
  change p = emp at hp
  subst p
  exact NomSepAlg.smul_emp π

theorem Proofs.closed_formula : supp (𝔸 := 𝔸) (Sum.inr () : 𝔸 ⊕ Unit) = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

private theorem handleSem_equivariant (π : FinPerm 𝔸) (a : 𝔸)
    (p : Part 𝔸 (World 𝔸) 𝔸) (hp : p ∈ handleSem 𝔸 a) :
    π • p ∈ handleSem 𝔸 (π • a) := by
  change p = hdl (World 𝔸) a a at hp
  subst p
  exact smul_hdl π a a

private theorem lockPost_moves (π : FinPerm 𝔸) (a : 𝔸)
    (y : 𝔸 × Part 𝔸 (World 𝔸) 𝔸) (hy : y ∈ lockPost 𝔸 a) :
    π • y ∈ lockPost 𝔸 (π a) := by
  change π • y.2 = cell (World 𝔸) (π y.1) (LCell.full false (π a))
  change y.2 = _ at hy
  rw [hy, smul_cell]
  rfl

private theorem lock_large (a : 𝔸) (E : Finset 𝔸) (ha : a ∈ E) :
    (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0) (fun _ _ => lockPost 𝔸 a)
      (fun _ _ => ∅) E (lockTree 𝔸) (hdl (World 𝔸) a a) ⊤ ∅ := by
  refine safeTot_newlock (Rf := a) (Proofs.lockTree_supported E) ?_
    (pR := hdl (World 𝔸) a a) rfl (join_emp _) (fun _ => noHeld_hdl) ?_
  · rw [supp_name]
    exact Finset.singleton_subset_iff.mpr ha
  · intro ℓ _ p' hj
    refine safeTot_ret (fun π hπ => ?_) (join_func hj (join_comm (join_emp _)))
    rw [Tree.smul_ret]
    exact congrArg Tree.ret (hπ ℓ (Finset.mem_insert_self _ _))

theorem Proofs.lock_forget (a : 𝔸) (s : Finset 𝔸) :
    (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0)
      (namesPostT fun _ => lockPost 𝔸 a) (namesStopT fun _ => ∅)
      {a} (lockTree 𝔸) (hdl (World 𝔸) a a) ⊤ ∅ := by
  have hs := lock_large a (insert a s) (Finset.mem_insert_self a s)
  refine hs.forget_names Proofs.machine_equivariant handleSem_equivariant (fun _ _ => rfl)
    FMap.w1 ?_ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a s)) ?_ ?_
    (Proofs.lockTree_supported {a}) ?_
  · refine Acts.op ?_
    intro φ p hp
    change p = hdl (World 𝔸) φ φ at hp
    rw [hp, supp_hdl]
    exact Finset.subset_insert _ _
  · intro O
    refine supports_set fun π hπ y hy => ?_
    have h := lockPost_moves π a y hy
    rwa [hπ a (Finset.mem_singleton_self a)] at h
  · exact fun _ => supports_set fun _ _ _ hy => hy.elim
  · rw [supp_hdl, supp_name, Finset.insert_eq_of_mem (Finset.mem_singleton_self a)]

theorem Proofs.lock_rename (π : FinPerm 𝔸) (a : 𝔸) (E : Finset 𝔸) (ha : a ∈ E) :
    (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0) (fun _ _ => lockPost 𝔸 (π a))
      (fun _ _ => ∅) (E.map π.toEmbedding) (lockTree 𝔸) (hdl (World 𝔸) (π a) (π a)) ⊤ ∅ := by
  have ht := (lock_large a E ha).smul Proofs.machine_equivariant handleSem_equivariant
    (fun _ _ => rfl) π (Sp := fun _ _ => ∅) (Q' := fun _ _ => lockPost 𝔸 (π a)) (Sp' := fun _ _ => ∅)
    (fun _ _ => lockPost_moves π a) (fun _ _ _ hy => hy.elim)
  rw [Proofs.lockTree_supported ∅ π (by simp), smul_hdl] at ht
  exact ht

omit [Infinite 𝔸] in
private theorem smul_joinTree (π : FinPerm 𝔸) (a : 𝔸) :
    π • joinTree 𝔸 a = joinTree 𝔸 (π a) := by
  unfold joinTree
  rw [Tree.smul_node_mk (X := Unit) (S := thrSig 𝔸 (sig 𝔸)) π (.inr .join) a]
  congr 1
  funext _
  exact Tree.smul_ret (S := thrSig 𝔸 (sig 𝔸)) π ()

theorem Proofs.join_at_level_zero (a : 𝔸) :
    (machine 𝔸).SafeTot True (emptySem 𝔸) (levelAt 𝔸 a) (fun _ _ => Set.univ)
      (fun _ _ => ∅) {a} (joinTree 𝔸 a) (hdl (World 𝔸) a (.inl a)) 1 ∅ := by
  have hc : Supports (↑({a} : Finset 𝔸) : Set 𝔸) (joinTree 𝔸 a) := by
    intro π hπ
    rw [smul_joinTree, hπ a (Finset.mem_singleton_self a)]
  refine safeTot_join hc (join_comm (join_emp _)) (fun _ => ?_) (fun _ _ _ _ => ?_)
  · simp [Below, levelAt]
  · exact safeTot_ret (fun π _ => Tree.smul_ret (S := thrSig 𝔸 (sig 𝔸)) π ()) (Set.mem_univ _)

theorem Proofs.same_level_map_fails (π : FinPerm 𝔸) (a : 𝔸) (ha : π a ≠ a)
    {Q : PostT 𝔸 (World 𝔸) (𝔸 ⊕ Unit) Unit} {Sp : PostP 𝔸 (World 𝔸) (𝔸 ⊕ Unit)} :
    ¬ (machine 𝔸).SafeTot True (emptySem 𝔸) (levelAt 𝔸 a) Q Sp
      (({a} : Finset 𝔸).map π.toEmbedding) (π • joinTree 𝔸 a)
      (π • hdl (World 𝔸) a (Sum.inl a : 𝔸 ⊕ Unit)) 1 ∅ := by
  rw [smul_joinTree, smul_hdl]
  intro hs
  obtain ⟨φ, p, hj, hb, _⟩ := hs.unfold.join (π a) (fun _ => Tree.ret ()) rfl
  have hm := hdl_sub (Sub.of_join_right hj)
  rw [hdl, FMap.val_single_self] at hm
  have he : Sum.inl (π a) = φ := congrArg Excl.val (Option.some.inj hm)
  have ht := (hb trivial).1
  rw [← he, levelAt, ite_eq_right (fun h => ha (Sum.inl.inj h))] at ht
  exact lt_irrefl _ ht

theorem Proofs.rename_level_map (π : FinPerm 𝔸) (a : 𝔸) :
    (machine 𝔸).SafeTot True (emptySem 𝔸) (fun φ => levelAt 𝔸 a (π⁻¹ • φ))
      (permutePost π (fun _ _ => Set.univ)) (permutePost π (fun _ _ => ∅))
      (({a} : Finset 𝔸).map π.toEmbedding) (π • joinTree 𝔸 a)
      (π • hdl (World 𝔸) a (Sum.inl a : 𝔸 ⊕ Unit)) 1 ∅ := by
  rw [SafeTot.smul_iff (lvl := levelAt 𝔸 a) (lvl' := fun φ => levelAt 𝔸 a (π⁻¹ • φ))
    Proofs.machine_equivariant Proofs.emptySem_equivariant
    π (fun φ => congrArg (levelAt 𝔸 a) (inv_smul_smul π φ))]
  exact Proofs.join_at_level_zero a

end SSA.Machine.SafeTransfer.Examples
