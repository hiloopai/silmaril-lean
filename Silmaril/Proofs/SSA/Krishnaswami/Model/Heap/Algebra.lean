module

public import Silmaril.SSA.Krishnaswami.Model.Heap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Heap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

namespace Val

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supp_eq (v : Val 𝔸) : supp (𝔸 := 𝔸) v = v.names := by
  refine Finset.Subset.antisymm
    (supp_subset fun _ hπ => smul_eq_self fun a ha => hπ a (Finset.mem_coe.2 ha)) ?_
  cases v with
  | num n => exact Finset.empty_subset _
  | name a =>
    intro b hb
    obtain rfl := Finset.mem_singleton.1 hb
    by_contra hns
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert b (supp (𝔸 := 𝔸) (name b)))
    rw [Finset.mem_insert, not_or] at hc
    have hfix : FinPerm.swap b c • name b = name b := smul_eq_of_fixes_supp fun d hd =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ hd)) (fun e => hc.2 (e ▸ hd))
    rw [smul_name, FinPerm.swap_apply_left] at hfix
    exact hc.1 (name.inj hfix)

end Val

namespace Heap

variable {𝔸 : Type}

theorem proof_ext_val {h h' : Heap 𝔸} (e : h.val = h'.val) : h = h' := by
  obtain ⟨d, v, hd⟩ := h
  obtain ⟨d', v', hd'⟩ := h'
  have e' : v = v' := e
  subst e'
  have e'' : d = d' := Finset.ext fun a => (hd a).trans (hd' a).symm
  subst e''
  rfl

theorem proof_val_eq_none {h : Heap 𝔸} {a : 𝔸} (ha : a ∉ h.dom) : h.val a = none := by
  by_contra hn
  exact ha ((h.hdom a).2 hn)

theorem proof_mem_dom_of_eq_some {h : Heap 𝔸} {a : 𝔸} {v : Val 𝔸} (e : h.val a = some v) :
    a ∈ h.dom :=
  (h.hdom a).2 (by rw [e]; exact Option.some_ne_none v)

theorem proof_one_smul (h : Heap 𝔸) : (1 : FinPerm 𝔸) • h = h := proof_ext_val (funext fun a => by
  rw [smul_val, inv_one, FinPerm.one_apply]
  cases h.val a with
  | none => rfl
  | some v => exact congrArg some (one_smul _ v))

theorem proof_mul_smul (π σ : FinPerm 𝔸) (h : Heap 𝔸) : (π * σ) • h = π • σ • h := proof_ext_val (funext fun a => by
  rw [smul_val, smul_val, smul_val, mul_inv_rev, FinPerm.mul_apply]
  cases h.val (σ⁻¹ (π⁻¹ a)) with
  | none => rfl
  | some v => exact congrArg some (mul_smul π σ v))

variable [DecidableEq 𝔸]

theorem proof_mem_rng {h : Heap 𝔸} {b : 𝔸} : b ∈ h.rng ↔ ∃ a, h.val a = some (Val.name b) := by
  unfold rng
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, -, hb⟩
    cases e : h.val a with
    | none => rw [e] at hb; cases hb
    | some v =>
      rw [e] at hb
      cases v with
      | num n => cases hb
      | name c =>
        obtain rfl := Finset.mem_singleton.1 hb
        exact ⟨a, e⟩
  · rintro ⟨a, e⟩
    exact ⟨a, proof_mem_dom_of_eq_some e, by rw [e]; exact Finset.mem_singleton_self b⟩

theorem proof_names_subset_rng {h : Heap 𝔸} {a : 𝔸} {v : Val 𝔸} (e : h.val a = some v) :
    v.names ⊆ h.rng := by
  cases v with
  | num n => exact Finset.empty_subset _
  | name b => exact Finset.singleton_subset_iff.2 (proof_mem_rng.2 ⟨a, e⟩)

theorem proof_smul_eq_self {π : FinPerm 𝔸} {h : Heap 𝔸} (hπ : ∀ a ∈ h.dom ∪ h.rng, π a = a) :
    π • h = h := by
  refine proof_ext_val (funext fun a => ?_)
  rw [smul_val]
  by_cases ha : a ∈ h.dom
  · have : π⁻¹ a = a := by
      conv_lhs => rw [← hπ a (Finset.mem_union_left _ ha)]
      exact FinPerm.inv_apply_self π a
    rw [this]
    cases e : h.val a with
    | none => rfl
    | some v =>
      exact congrArg some (Val.smul_eq_self fun b hb =>
        hπ b (Finset.mem_union_right _ (proof_names_subset_rng e hb)))
  · have : π⁻¹ a ∉ h.dom := fun hin => by
      have e := hπ _ (Finset.mem_union_left _ hin)
      rw [FinPerm.apply_inv_self] at e
      exact ha (e ▸ hin)
    rw [proof_val_eq_none ha, proof_val_eq_none this]
    rfl

theorem proof_union_comm {h g : Heap 𝔸} (hd : Disjoint h.dom g.dom) : union h g = union g h := by
  refine proof_ext_val (funext fun a => ?_)
  show (h.val a).or (g.val a) = (g.val a).or (h.val a)
  by_cases ha : a ∈ h.dom
  · rw [proof_val_eq_none (Finset.disjoint_left.1 hd ha)]
    cases h.val a <;> rfl
  · rw [proof_val_eq_none ha]
    cases g.val a <;> rfl

theorem proof_smul_union (π : FinPerm 𝔸) (h g : Heap 𝔸) : π • union h g = union (π • h) (π • g) := by
  refine proof_ext_val (funext fun a => ?_)
  show ((h.val (π⁻¹ a)).or (g.val (π⁻¹ a))).map (fun v => π • v) =
    ((h.val (π⁻¹ a)).map fun v => π • v).or ((g.val (π⁻¹ a)).map fun v => π • v)
  cases h.val (π⁻¹ a) <;> rfl

theorem proof_rng_union {h g : Heap 𝔸} (hd : Disjoint h.dom g.dom) :
    (union h g).rng = h.rng ∪ g.rng := by
  ext b
  rw [Finset.mem_union, proof_mem_rng, proof_mem_rng, proof_mem_rng]
  constructor
  · rintro ⟨a, e⟩
    have e' : (h.val a).or (g.val a) = some (Val.name b) := e
    cases eh : h.val a with
    | none =>
      rw [eh] at e'
      exact Or.inr ⟨a, e'⟩
    | some v =>
      rw [eh] at e'
      exact Or.inl ⟨a, eh.trans e'⟩
  · rintro (⟨a, e⟩ | ⟨a, e⟩)
    · exact ⟨a, show (h.val a).or (g.val a) = _ by rw [e]; rfl⟩
    · refine ⟨a, show (h.val a).or (g.val a) = _ from ?_⟩
      rw [proof_val_eq_none (Finset.disjoint_right.1 hd (proof_mem_dom_of_eq_some e)), e]
      rfl

theorem proof_union_assoc (a b c : Heap 𝔸) : union (union a b) c = union a (union b c) := by
  refine proof_ext_val (funext fun x => ?_)
  show ((a.val x).or (b.val x)).or (c.val x) = (a.val x).or ((b.val x).or (c.val x))
  cases a.val x <;> rfl

theorem proof_join_assoc : ∀ {a b c ab abc : Heap 𝔸},
    IsJoin a b ab → IsJoin ab c abc → ∃ bc, IsJoin b c bc ∧ IsJoin a bc abc := by
  rintro a b c ab abc ⟨hd, rfl⟩ ⟨hd', rfl⟩
  have hd'' : Disjoint (a.dom ∪ b.dom) c.dom := hd'
  rw [Finset.disjoint_union_left] at hd''
  refine ⟨union b c, ⟨hd''.2, rfl⟩, ?_, proof_union_assoc a b c⟩
  show Disjoint a.dom (b.dom ∪ c.dom)
  rw [Finset.disjoint_union_right]
  exact ⟨hd, hd''.1⟩

theorem proof_join_cancel : ∀ {h h' g w : Heap 𝔸},
    IsJoin h g w → IsJoin h' g w → h = h' := by
  rintro h h' g w ⟨hd, rfl⟩ ⟨hd', e⟩
  refine proof_ext_val (funext fun a => ?_)
  have ea : (h.val a).or (g.val a) = (h'.val a).or (g.val a) := congrFun (congrArg val e) a
  by_cases ha : a ∈ g.dom
  · rw [proof_val_eq_none (Finset.disjoint_right.1 hd ha), proof_val_eq_none (Finset.disjoint_right.1 hd' ha)]
  · rw [proof_val_eq_none ha] at ea
    simpa using ea

theorem proof_join_smul : ∀ (π : FinPerm 𝔸) {h g w : Heap 𝔸},
    IsJoin h g w → IsJoin (π • h) (π • g) (π • w) := by
  rintro π h g w ⟨hd, rfl⟩
  refine ⟨?_, proof_smul_union π h g⟩
  show Disjoint (h.dom.map π.toEmbedding) (g.dom.map π.toEmbedding)
  rw [Finset.disjoint_map]
  exact hd

end Heap

end SSA
