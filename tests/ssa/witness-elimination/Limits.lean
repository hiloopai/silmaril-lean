module

public import Silmaril.SSA.WitnessElimination.Table.Thms
public import Silmaril.SSA.WitnessElimination.Combined.Thms
public import Silmaril.SSA.WitnessViews.Thms
public import Silmaril.SSA.WitnessElimination.Reduction.Thms

/-! Independent limits on using a single cell in Neel Krishnaswami's
base calculus. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessPackets.Fresh.Limits
open Ref SSA.Std Nom RecordBasis RecordSaturation SepAlg WitnessElimination
abbrev Loc : sig.Ty := .base .loc
abbrev I := model ℕ

/-- Two independent argument names cannot be encoded in one word. -/
theorem twoNames : ¬ Nonempty (Code ℕ (.prod Loc Loc)) := by
  rintro ⟨c⟩
  let x : I.ty (.prod Loc Loc) := (0, 1)
  have s : supp (𝔸 := ℕ) x ⊆ supp (c.word x) := supp_subset (by
    intro π h
    apply c.inj
    rw [c.perm, smul_eq_of_fixes_supp h])
  have k := Finset.card_le_card s
  change (supp (𝔸 := ℕ) ((0 : ℕ), (1 : ℕ))).card ≤ (supp (𝔸 := ℕ) (c.word x)).card at k
  cases e : c.word x <;> simp [supp_prod, supp_name, e, Val.supp_num, Val.supp_name] at k

/-- Every input carries its exact size at the argument address.
Consequently larger inputs cannot be discarded as framed smaller ones. -/
def family : Assn I [Loc, Loc] where
  sat δ := {w | w.val δ.2 = some (.num w.dom.card) ∧ δ.1.2 ∉ supp w}
  smul_mem π δ w h := by
    change (π • w).val (π δ.2) = some (.num (π • w).dom.card) ∧ π δ.1.2 ∉ supp (π • w)
    rw [Heap.smul_val, Heap.smul_dom, Finset.card_map, ← map_supp, mem_map_perm]
    simp [h.1, h.2]

private def heap (n : ℕ) : Heap ℕ where
  dom := Finset.range (n + 1)
  val i := if i < n + 1 then some (if i = 0 then .num (n + 1) else .name (n + i)) else none
  hdom i := by by_cases h : i < n + 1 <;> simp [h]

theorem outside : Outside family := by
  rintro γ x w ⟨_, h, _⟩
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) ((γ, x), w))
  have a : k ∉ supp w := by rw [supp_prod] at hk; exact fun e => hk (Finset.mem_union_right _ e)
  refine ⟨k, ⟨h, a⟩, ?_⟩
  change ¬ supp (𝔸 := ℕ) (k : ℕ) ⊆ supp ((γ, x), w)
  rwa [supp_name, Finset.singleton_subset_iff]

theorem minimal : Antichain (hidden family) := by
  rintro ⟨γ, x⟩ p f w ⟨_, a, _⟩ ⟨_, b, _⟩ j
  have size := Val.num.inj (Option.some.inj ((Heap.join_val j a).symm.trans b))
  change p.dom.card = w.dom.card at size
  have eq : w.dom = p.dom ∪ f.dom := congrArg Heap.dom j.2
  rw [eq, Finset.card_union_of_disjoint j.1] at size
  have small : f.dom = ∅ := Finset.card_eq_zero.mp (by omega)
  apply Heap.ext_val
  funext i
  exact Heap.val_eq_none (by simp [small])

theorem arbitrarilyMany (n : ℕ) :
    ∃ w : Heap ℕ, w ∈ (hidden family).sat ((), 0) ∧ n ≤ (exceptions family () 0 w).card := by
  classical
  let w := heap n
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) w)
  refine ⟨w, ⟨a, ?_, ha⟩, ?_⟩
  · change w.val 0 = some (.num w.dom.card)
    change (if 0 < n + 1 then some (Val.num (n + 1)) else none) = some (.num (Finset.range (n + 1)).card)
    simp
  let f (i : ℕ) := n + (i + 1)
  have sub : (Finset.range n).image f ⊆ exceptions family () 0 w := by
    rintro k h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have hi' := Finset.mem_range.mp hi
    have e : w.val (i + 1) = some (.name (f i)) := by
      change (if i + 1 < n + 1 then some (Val.name (n + (i + 1))) else none) = _
      simp [hi', f]
    have m : f i ∈ supp w := by
      have t := Heap.supp_val_subset e
      rwa [Val.supp_name, Finset.singleton_subset_iff] at t
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨m, ?_⟩, ?_⟩
    · change f i ∉ supp (𝔸 := ℕ) ((), (0 : ℕ)) ∪ Finset.range (n + 1)
      simp [supp_prod, supp_punit, supp_name, f]
    · rintro ⟨y, hy, _, q⟩
      change f i ∈ supp (𝔸 := ℕ) (y : ℕ) at hy
      rw [supp_name, Finset.mem_singleton] at hy
      exact q (hy ▸ m)
  have size := Finset.card_le_card sub
  have inj : Function.Injective f := fun _ _ h => by dsimp [f] at h; omega
  rwa [Finset.card_image_of_injective _ inj, Finset.card_range] at size

theorem noParameter : ¬ ∃ Z, Enough family Z := by
  intro ok
  obtain ⟨_, n, h⟩ := enough_iff.mp ok
  obtain ⟨w, p, k⟩ := arbitrarilyMany (n + 1)
  exact (Nat.not_succ_le_self n) (k.trans (h () 0 w p))

-- The same inputs with the one-atom witness in all three name sorts.
abbrev test := diagonal family

theorem sameDomain : hidden test = hidden family :=
  diagonal_covers (fun _ _ _ y _ => ⟨y, rfl⟩)

private theorem atom (a : ℕ) : supp (𝔸 := ℕ) (triple a) = {a} := by
  change supp (𝔸 := ℕ) (a, a, a) = {a}
  simp [supp_prod, supp_name]

private theorem owned {x : ℕ} {w : Heap ℕ} (p : w.val x = some (.num w.dom.card)) :
    x ∈ supp w :=
  Heap.dom_subset_supp w ((w.hdom x).mpr (by rw [p]; exact Option.some_ne_none _))

theorem outOnly : Uniform test := by
  right
  rintro γ x w y ⟨a, e, p, h⟩ sub
  change y = triple a at e
  rw [e, atom, Finset.singleton_subset_iff] at sub
  change a ∈ supp (𝔸 := ℕ) ((γ, (x : ℕ)), w) at sub
  rw [supp_prod, supp_prod, supp_punit, Finset.empty_union, supp_name, Finset.mem_union,
    Finset.mem_singleton] at sub
  cases sub with
  | inl eq => exact h (eq.symm ▸ owned p)
  | inr b => exact h b

theorem one : OneOrbit test := by
  rintro γ x w y z ⟨a, e, p, h⟩ ⟨b, e', _, f⟩
  let π := FinPerm.swap a b
  have fixed (k : ℕ) (m : k ∈ supp w) : π k = k :=
    FinPerm.swap_apply_of_ne_of_ne (fun t => h (t ▸ m)) (fun t => f (t ▸ m))
  change y = triple a at e
  change z = triple b at e'
  refine ⟨π, rfl, fixed x (owned p), smul_eq_of_fixes_supp fixed, ?_⟩
  rw [e, e']
  exact congrArg triple (FinPerm.swap_apply_left a b)

theorem invisible : (visible test).Entails .bot := by
  rintro ⟨⟨γ, y⟩, x⟩ w ⟨⟨a, e, p, h⟩, v⟩
  change y = triple a at e
  change supp (𝔸 := ℕ) (x : ℕ) ⊆ supp (γ, y) at v
  rw [e, supp_name, supp_prod, supp_punit, atom, Finset.empty_union,
    Finset.singleton_subset_iff, Finset.mem_singleton] at v
  exact h (v ▸ owned p)

theorem ambiguousInputs : (hidden test).Entails (ambiguous (hidden test)) := by
  rintro ⟨γ, x⟩ w p
  refine WitnessViews.ambiguous_of_disjoint p (by rw [supp_punit]; exact Finset.disjoint_empty_right _) ?_
  change ¬ supp (𝔸 := ℕ) (x : ℕ) ⊆ supp γ
  simp [supp_punit, supp_name]

theorem retained : WitnessViews.retain test = test := by
  apply Assn.ext
  rintro ⟨⟨γ, y⟩, x⟩
  ext w
  refine ⟨fun h => h.1, fun h => ⟨h, ⟨x, y, h⟩, w, ⟨x, .inr ⟨y, h, ?_⟩⟩, .refl⟩⟩
  obtain ⟨a, e, p, _⟩ := h
  obtain ⟨b, f⟩ := Infinite.exists_notMem_finset (Insert.insert a (supp (𝔸 := ℕ) w))
  have ne : triple b ≠ y := fun d => f (Finset.mem_insert.mpr (.inl (congrArg Prod.fst (d.trans e))))
  exact ⟨triple b, ne, w, ⟨b, rfl, p, fun t => f (Finset.mem_insert_of_mem t)⟩,
    w, emp, emp, join_comm (join_emp w), join_comm (join_emp w)⟩

theorem allRemain (es : List (Tm sig .pure [] Aliases)) : uncovered test es = hidden test := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rintro e _ ⟨q, _, t, _⟩
  rw [fiber_at] at t
  obtain ⟨a, g, _⟩ := t
  change (model ℕ).val e γ = triple a at g
  have h' := supp_cons_val (I := model ℕ) e γ
  rw [g, supp_prod, atom, supp_punit, Finset.empty_union] at h'
  exact Finset.singleton_ne_empty _ h'

/-- The new reduction still has unbounded exceptions even at a
single location witness. -/
theorem coreRemains (es : List (Tm sig .pure [] Loc)) : Table.core family es = hidden family := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, ?_⟩, ⟨h, w, ?_, .refl⟩, h, w, ?_, .refl⟩⟩
  · intro e _
    have p := supp_cons_val (I := model ℕ) e γ
    change supp (𝔸 := ℕ) (γ, ((model ℕ).val e γ : ℕ)) = supp γ at p
    rw [supp_prod, supp_punit, supp_name, Finset.empty_union] at p
    exact (Finset.singleton_ne_empty _ p).elim
  · obtain ⟨a, p, q⟩ := h
    obtain ⟨b, f⟩ := Infinite.exists_notMem_finset (Insert.insert (a : ℕ) (supp (𝔸 := ℕ) w))
    refine .inr ⟨a, ⟨p, q⟩, b, fun e => f (Finset.mem_insert.mpr (.inl e)), w, ?_,
      w, emp, emp, join_comm (join_emp w), join_comm (join_emp w)⟩
    exact ⟨p, fun g => f (Finset.mem_insert_of_mem g)⟩
  · rw [← sameDomain] at h ⊢
    exact ambiguousInputs _ h

theorem noTripleParameter : ¬ ∃ Z, Enough test Z := by
  rintro ⟨Z, h⟩
  apply noParameter
  refine ⟨Z, fun γ x w p => ?_⟩
  obtain ⟨z, f⟩ := h γ x w (sameDomain.symm ▸ p)
  refine ⟨z, fun k d => ?_⟩
  obtain ⟨y, s, a, e, q⟩ := f k d
  change y = triple a at e
  rw [e, atom, ← supp_name a] at s
  exact ⟨a, s, q⟩

/-- Even this collection of obstructions can coexist with a derived
conclusion at two distinct labels. -/
theorem comparable :
    let L := LTyR.arr (I := I) (Γ := []) Loc .top .one
    let t := RTm.fst (RTm.pair .stoup .top)
    EqAt L.wk t.wk RTm.stoup.wk test ∧ EqAt L t .stoup (hidden test) := by
  have project {Γ : Ctx sig} (P : Assn I (Loc :: Γ)) :
      EqAt (.arr Loc .top .one) (.fst (.pair .stoup .top)) .stoup P := by
    have a : Der (specs ℕ) (HeapTypicality.effects ℕ)
        (.lab .part (.arr Loc .top .one) .stoup (.arr Loc P .none)) :=
      Der.stoup.subLab (.arr (fun _ _ _ => trivial) (Fx.one_le _))
    exact .andBeta1 ((a.pair .top).fst) a
  exact ⟨project test, project (hidden test)⟩

end SSA.WitnessPackets.Fresh.Limits
