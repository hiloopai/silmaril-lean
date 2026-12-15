module

public import Silmaril.SSA.Krishnaswami.Thread.FMap.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/FMap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

namespace FMap

variable {𝔸 : Type*} {β : Type*}

section Ops

variable [DecidableEq 𝔸]

variable [SMul (FinPerm 𝔸) β]

omit [DecidableEq 𝔸] [SMul (FinPerm 𝔸) β] in
private theorem inv_apply_eq_iff {π : FinPerm 𝔸} {x a : 𝔸} : π⁻¹ x = a ↔ x = π a :=
  ⟨fun e => by rw [← e, FinPerm.apply_inv_self], fun e => by rw [e, FinPerm.inv_apply_self]⟩

theorem proof_smul_single (π : FinPerm 𝔸) (a : 𝔸) (b : β) :
    π • single a b = single (π a) (π • b) := by
  refine ext_val (funext fun x => ?_)
  rw [smul_val, val_single, val_single]
  by_cases h : x = π a
  · rw [ite_eq_left (inv_apply_eq_iff.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun e => h (inv_apply_eq_iff.1 e)), ite_eq_right h]
    rfl

theorem proof_smul_insert (π : FinPerm 𝔸) (m : FMap 𝔸 β) (a : 𝔸) (b : β) :
    π • m.insert a b = (π • m).insert (π a) (π • b) := by
  refine ext_val (funext fun x => ?_)
  rw [smul_val, val_insert, val_insert]
  by_cases h : x = π a
  · rw [ite_eq_left (inv_apply_eq_iff.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun e => h (inv_apply_eq_iff.1 e)), ite_eq_right h]
    rfl

theorem proof_smul_erase (π : FinPerm 𝔸) (m : FMap 𝔸 β) (a : 𝔸) :
    π • m.erase a = (π • m).erase (π a) := by
  refine ext_val (funext fun x => ?_)
  rw [smul_val, val_erase, val_erase]
  by_cases h : x = π a
  · rw [ite_eq_left (inv_apply_eq_iff.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun e => h (inv_apply_eq_iff.1 e)), ite_eq_right h]
    rfl

end Ops

section Supp

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]

theorem proof_dom_subset_supp (m : FMap 𝔸 β) : m.dom ⊆ supp (𝔸 := 𝔸) m := fun a ha => by
  by_contra hns
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (m.dom ∪ supp (𝔸 := 𝔸) m)
  rw [Finset.mem_union, not_or] at hc
  have hfix : FinPerm.swap a c • m = m := smul_eq_of_fixes_supp fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ hb)) (fun e => hc.2 (e ▸ hb))
  have hv : (m.val c).map (fun v => FinPerm.swap a c • v) = m.val a := by
    have := congrFun (congrArg val hfix) a
    rw [smul_val, FinPerm.swap_inv, FinPerm.swap_apply_left] at this
    exact this
  rw [val_eq_none hc.1] at hv
  exact (m.hdom a).1 ha hv.symm

theorem proof_supp_val_subset {m : FMap 𝔸 β} {a : 𝔸} {b : β} (e : m.val a = some b) :
    supp (𝔸 := 𝔸) b ⊆ supp m :=
  supp_subset fun π hπ => by
    have hfix : π • m = m := smul_eq_of_fixes_supp fun x hx => hπ x (Finset.mem_coe.2 hx)
    have ha : π⁻¹ a = a := by
      conv_lhs => rw [← hπ a (Finset.mem_coe.2 (proof_dom_subset_supp m (mem_dom_of_eq_some e)))]
      exact FinPerm.inv_apply_self π a
    have := congrFun (congrArg val hfix) a
    rw [smul_val, ha, e] at this
    exact Option.some.inj this

theorem proof_supp_eq (m : FMap 𝔸 β) :
    supp (𝔸 := 𝔸) m = m.dom ∪ m.dom.biUnion fun a => (m.val a).elim ∅ (supp (𝔸 := 𝔸)) := by
  refine Finset.Subset.antisymm (supp_subset fun π hπ => smul_eq_self
    (fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ ha))) fun a b e =>
      smul_eq_of_fixes_supp fun x hx => hπ x (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨a, mem_dom_of_eq_some e, by rw [e]; exact hx⟩))))
    (Finset.union_subset (proof_dom_subset_supp m) (Finset.biUnion_subset.2 fun a _ => ?_))
  cases e : m.val a with
  | none => exact Finset.empty_subset _
  | some b => exact proof_supp_val_subset e

theorem proof_mem_supp {m : FMap 𝔸 β} {x : 𝔸} :
    x ∈ supp (𝔸 := 𝔸) m ↔ x ∈ m.dom ∨ ∃ a b, m.val a = some b ∧ x ∈ supp (𝔸 := 𝔸) b := by
  rw [proof_supp_eq, Finset.mem_union, Finset.mem_biUnion]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, -, hx⟩
    cases e : m.val a with
    | none => rw [e] at hx; cases hx
    | some b => rw [e] at hx; exact ⟨a, b, e, hx⟩
  · rintro ⟨a, b, e, hx⟩
    exact ⟨a, mem_dom_of_eq_some e, by rw [e]; exact hx⟩

end Supp

section Join

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomCell 𝔸 β]

theorem proof_join_iff {m₁ m₂ m : FMap 𝔸 β} :
    Join m₁ m₂ m ↔ ∀ a, OJoin (m₁.val a) (m₂.val a) (m.val a) :=
  Iff.rfl

variable {m₁ m₂ m : FMap 𝔸 β} {a : 𝔸}

theorem proof_join_dom (h : Join m₁ m₂ m) : m.dom = m₁.dom ∪ m₂.dom := by
  ext x
  rw [Finset.mem_union, m.hdom, m₁.hdom, m₂.hdom, ne_eq, ne_eq, ne_eq,
    (proof_join_iff.1 h x).eq_none_iff]
  tauto

theorem proof_join_val_left_none (h : Join m₁ m₂ m) (e : m₁.val a = none) : m.val a = m₂.val a := by
  have := proof_join_iff.1 h a
  rw [e] at this
  exact OJoin.none_left_iff.1 this

theorem proof_join_val_right_none (h : Join m₁ m₂ m) (e : m₂.val a = none) : m.val a = m₁.val a := by
  have := proof_join_iff.1 h a
  rw [e] at this
  exact OJoin.none_right_iff.1 this

theorem proof_join_val_some {x y : β} (h : Join m₁ m₂ m) (e₁ : m₁.val a = some x)
    (e₂ : m₂.val a = some y) : ∃ z, Cell.cjoin x y z ∧ m.val a = some z := by
  have := proof_join_iff.1 h a
  rw [e₁, e₂] at this
  exact OJoin.some_some_iff.1 this

theorem proof_w1 : NomSepAlg.W1 𝔸 (FMap 𝔸 β) := by
  intro m₁ m₂ m h
  ext x
  rw [Finset.mem_union, proof_mem_supp, proof_mem_supp, proof_mem_supp, proof_join_dom h, Finset.mem_union]
  constructor
  · rintro ((h1 | h2) | ⟨a, c, e, hx⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
    · cases e₁ : m₁.val a with
      | none => exact Or.inr (Or.inr ⟨a, c, (proof_join_val_left_none h e₁).symm.trans e, hx⟩)
      | some u =>
        cases e₂ : m₂.val a with
        | none => exact Or.inl (Or.inr ⟨a, c, (proof_join_val_right_none h e₂).symm.trans e, hx⟩)
        | some v =>
          obtain ⟨z, hz, ez⟩ := proof_join_val_some h e₁ e₂
          obtain rfl : z = c := Option.some.inj (ez.symm.trans e)
          rw [NomCell.cjoin_supp hz, Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact Or.inl (Or.inr ⟨a, u, e₁, hx⟩)
          · exact Or.inr (Or.inr ⟨a, v, e₂, hx⟩)
  · rintro ((h1 | ⟨a, u, e₁, hx⟩) | (h2 | ⟨a, v, e₂, hx⟩))
    · exact Or.inl (Or.inl h1)
    · right
      cases e₂ : m₂.val a with
      | none => exact ⟨a, u, (proof_join_val_right_none h e₂).trans e₁, hx⟩
      | some v =>
        obtain ⟨z, hz, ez⟩ := proof_join_val_some h e₁ e₂
        exact ⟨a, z, ez, by rw [NomCell.cjoin_supp hz]; exact Finset.mem_union_left _ hx⟩
    · exact Or.inl (Or.inr h2)
    · right
      cases e₁ : m₁.val a with
      | none => exact ⟨a, v, (proof_join_val_left_none h e₁).trans e₂, hx⟩
      | some u =>
        obtain ⟨z, hz, ez⟩ := proof_join_val_some h e₁ e₂
        exact ⟨a, z, ez, by rw [NomCell.cjoin_supp hz]; exact Finset.mem_union_right _ hx⟩

end Join

theorem proof_join_excl_disjoint [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]
    {m₁ m₂ m : FMap 𝔸 (Excl β)} (h : Join m₁ m₂ m) : Disjoint m₁.dom m₂.dom :=
  Finset.disjoint_left.2 fun _ h1 h2 => by
    obtain ⟨x, e₁⟩ := mem_dom_iff.1 h1
    obtain ⟨y, e₂⟩ := mem_dom_iff.1 h2
    obtain ⟨z, hz, -⟩ := proof_join_val_some h e₁ e₂
    exact Excl.not_cjoin hz

section Join

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomCell 𝔸 β]

variable {m₁ m₂ m : FMap 𝔸 β} {a : 𝔸}

theorem proof_join_single_of_not_mem {b : β} (ha : a ∉ m.dom) :
    Join m (single a b) (m.insert a b) :=
  proof_join_iff.2 fun x => by
    by_cases hx : x = a
    · subst hx
      rw [val_eq_none ha, val_single_self, val_insert_self]
      exact OJoin.none_left _
    · rw [val_single_of_ne hx, val_insert_of_ne _ hx]
      exact OJoin.none_right _

theorem proof_join_erase_single {b : β} (e : m.val a = some b) :
    Join (m.erase a) (single a b) m :=
  proof_join_iff.2 fun x => by
    by_cases hx : x = a
    · subst hx
      rw [val_erase_self, val_single_self, e]
      exact OJoin.none_left _
    · rw [val_erase_of_ne _ hx, val_single_of_ne hx]
      exact OJoin.none_right _

end Join

end FMap

end SSA
