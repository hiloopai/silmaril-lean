module

public import Silmaril.SSA.EntryExchange.Defs

/-! Mask every occurrence of a single name, including aliases in other fields. -/

@[expose] public noncomputable section
namespace SSA.EntryExchange.Proofs

open Ref SSA.Std Nom
variable {N G X Y Z T : Type} [DecidableEq N] [Infinite N] [Nominal N G]
  [Nominal N X] [Nominal N Y] [Nominal N Z] [Nominal N T]

structure Mask (N G X Y : Type) [DecidableEq N] [Infinite N]
    [Nominal N G] [Nominal N X] [Nominal N Y] where
  hide : Val N → X → Y
  rename : ∀ (π : FinPerm N) v x, hide (π • v) (π • x) = π • hide v x
  inj : ∀ v, Function.Injective (hide v)
  absent : ∀ v x, supp (𝔸 := N) (hide v x) ⊆ supp x \ supp v
  pick : G → X → Val N
  pick_smul : ∀ (π : FinPerm N) γ x, pick (π • γ) (π • x) = π • pick γ x
  progress : ∀ γ x, ¬ supp (𝔸 := N) x ⊆ supp γ → ∃ a ∈ supp x \ supp γ, a ∈ supp (𝔸 := N) (pick γ x)

private theorem exact_support (f : X → Y) (m : ∀ (π : FinPerm N) x, f (π • x) = π • f x)
    (i : Function.Injective f) (x : X) : supp (𝔸 := N) (f x) = supp x :=
  Finset.Subset.antisymm (supp_map_subset f m x)
    (supp_subset fun π h => i ((m π x).trans (supp_supports (f x) π h)))

theorem left_support (x : X) : supp (𝔸 := N) (Sum.inl x : X ⊕ Y) = supp x :=
  exact_support Sum.inl (fun _ _ => rfl) Sum.inl_injective x

theorem right_support (y : Y) : supp (𝔸 := N) (Sum.inr y : X ⊕ Y) = supp y :=
  exact_support Sum.inr (fun _ _ => rfl) Sum.inr_injective y

theorem seen_smul (π : FinPerm N) (x : X) (γ : G) :
    supp (𝔸 := N) (π • x) ⊆ supp (π • γ) ↔ supp (𝔸 := N) x ⊆ supp γ := by
  constructor
  · intro h a ha
    have hx : π a ∈ supp (π • x) := mem_supp_smul.mpr (by simpa using ha)
    simpa using mem_supp_smul.mp (h hx)
  · exact fun h _ a => mem_supp_smul.mpr (h (mem_supp_smul.mp a))

private def fixed (s : ∀ x : X, supp (𝔸 := N) x = ∅) : Mask N G X X where
  hide _ x := x
  rename _ _ _ := rfl
  inj _ := Function.injective_id
  absent _ x := by rw [s]; exact Finset.empty_subset _
  pick _ _ := .num 0
  pick_smul _ _ _ := rfl
  progress _ x h := (h (by rw [s x]; exact Finset.empty_subset _)).elim

private theorem same {a : N} {v u : Val N} (h : a ∈ supp v) (g : a ∈ supp u) : v = u := by
  cases v <;> cases u <;> simp_all [Val.supp_num, Val.supp_name]

private def field (f : X → Val N) (m : ∀ (π : FinPerm N) x, f (π • x) = π • f x)
    (i : Function.Injective f) : Mask N G X (PUnit ⊕ X) where
  hide v x := if f x = v then .inl .unit else .inr x
  rename π v x := by
    rw [m]
    by_cases h : f x = v
    · rw [h, ite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [ite_eq_right (fun a => h (smul_left_cancel π a)), ite_eq_right h]; rfl
  inj v x y h := by
    dsimp only at h
    split at h <;> split at h
    · rename_i hx hy
      exact i (hx.trans hy.symm)
    · contradiction
    · contradiction
    · exact Sum.inr.inj h
  absent v x := by
    split
    · rw [left_support, Std.supp_punit]
      exact Finset.empty_subset _
    · rename_i h
      rw [right_support, ← exact_support f m i]
      exact fun _ hx => Finset.mem_sdiff.mpr ⟨hx, fun hv => h (same hx hv)⟩
  pick _ x := f x
  pick_smul π _ x := m π x
  progress γ x h := by
    obtain ⟨a, hx, hg⟩ := Finset.not_subset.mp h
    exact ⟨a, Finset.mem_sdiff.mpr ⟨hx, hg⟩, (exact_support f m i x).symm ▸ hx⟩

private def choice (p : Mask N G X Y) (q : Mask N G Z T) : Mask N G (X ⊕ Z) (Y ⊕ T) where
  hide v := Sum.map (p.hide v) (q.hide v)
  rename π v := by
    rintro (x | z)
    · exact congrArg Sum.inl (p.rename π v x)
    · exact congrArg Sum.inr (q.rename π v z)
  inj v := by
    rintro (x | z) (x' | z') h
    · exact congrArg Sum.inl (p.inj v (Sum.inl.inj h))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (q.inj v (Sum.inr.inj h))
  absent v := by
    rintro (x | z)
    · simpa only [Sum.map_inl, left_support] using p.absent v x
    · simpa only [Sum.map_inr, right_support] using q.absent v z
  pick γ := Sum.elim (p.pick γ) (q.pick γ)
  pick_smul π γ := by
    rintro (x | z)
    · exact p.pick_smul π γ x
    · exact q.pick_smul π γ z
  progress γ := by
    rintro (x | z)
    · rw [left_support]; exact p.progress γ x
    · rw [right_support]; exact q.progress γ z

private def fields (p : Mask N G X Y) (q : Mask N G Z T) : Mask N G (X × Z) (Y × T) where
  hide v x := (p.hide v x.1, q.hide v x.2)
  rename π v x := Prod.ext (p.rename π v x.1) (q.rename π v x.2)
  inj v x y h := Prod.ext (p.inj v (Prod.mk.inj h).1) (q.inj v (Prod.mk.inj h).2)
  absent v := by
    rintro ⟨x, z⟩
    rw [supp_prod, supp_prod, Finset.union_sdiff_distrib]
    exact Finset.union_subset_union (p.absent v x) (q.absent v z)
  pick γ x := if supp (𝔸 := N) x.1 ⊆ supp γ then q.pick γ x.2 else p.pick γ x.1
  pick_smul π γ x := by
    change (if supp (𝔸 := N) (π • x.1) ⊆ supp (π • γ) then q.pick (π • γ) (π • x.2)
      else p.pick (π • γ) (π • x.1)) = _
    simp only [seen_smul, p.pick_smul, q.pick_smul, smul_ite]
  progress γ := by
    rintro ⟨x, z⟩ h
    rw [supp_prod] at h ⊢
    rw [Finset.union_sdiff_distrib]
    split
    · rename_i a
      obtain ⟨b, f, g⟩ := q.progress γ z (fun c => h (Finset.union_subset a c))
      exact ⟨b, Finset.mem_union_right _ f, g⟩
    · rename_i a
      obtain ⟨b, f, g⟩ := p.progress γ x a
      exact ⟨b, Finset.mem_union_left _ f, g⟩

/-- No order on the names is used. Use the field order of the argument sort. -/
theorem mask_exists (A : sig.Ty) :
    ∃ B : sig.Ty, Nonempty (Mask N G ((model N).ty A) ((model N).ty B)) := by
  induction A with
  | zero => exact ⟨.zero, ⟨fixed fun x => nomatch x⟩⟩
  | unit => exact ⟨.unit, ⟨fixed Std.supp_punit⟩⟩
  | base b =>
    refine ⟨.sum .unit (.base b), ?_⟩
    cases b
    case val => exact ⟨field id (fun _ _ => rfl) Function.injective_id⟩
    all_goals exact ⟨field Val.name (fun _ _ => rfl) (fun _ _ a => Val.name.inj a)⟩
  | sum a b ih ik =>
    obtain ⟨c, ⟨p⟩⟩ := ih
    obtain ⟨d, ⟨q⟩⟩ := ik
    exact ⟨.sum c d, ⟨choice p q⟩⟩
  | prod a b ih ik =>
    obtain ⟨c, ⟨p⟩⟩ := ih
    obtain ⟨d, ⟨q⟩⟩ := ik
    exact ⟨.prod c d, ⟨fields p q⟩⟩

end SSA.EntryExchange.Proofs
