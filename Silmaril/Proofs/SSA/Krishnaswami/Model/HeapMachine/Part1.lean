module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/HeapMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸]

namespace Heap

theorem proof_smul_set (π : FinPerm 𝔸) (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    π • h.set l v = (π • h).set (π l) (π • v) := by
  refine ext_val (funext fun a => ?_)
  rw [smul_val, set_val, set_val, smul_val]
  by_cases e : a = π l
  · rw [ite_eq_left e, ite_eq_left (by rw [e, FinPerm.inv_apply_self])]
    rfl
  · rw [ite_eq_right e, ite_eq_right fun e' => e (by rw [← e', FinPerm.apply_inv_self])]

@[local simp] theorem proof_erase_dom (h : Heap 𝔸) (l : 𝔸) : (h.erase l).dom = h.dom.erase l := rfl

theorem proof_erase_val (h : Heap 𝔸) (l : 𝔸) (a : 𝔸) :
    (h.erase l).val a = if a = l then none else h.val a := rfl

theorem proof_smul_erase (π : FinPerm 𝔸) (h : Heap 𝔸) (l : 𝔸) :
    π • h.erase l = (π • h).erase (π l) := by
  refine ext_val (funext fun a => ?_)
  rw [smul_val, proof_erase_val, proof_erase_val, smul_val]
  by_cases e : a = π l
  · rw [ite_eq_left e, ite_eq_left (by rw [e, FinPerm.inv_apply_self])]
    rfl
  · rw [ite_eq_right e, ite_eq_right fun e' => e (by rw [← e', FinPerm.apply_inv_self])]

theorem proof_union_val (h g : Heap 𝔸) (a : 𝔸) : (union h g).val a = (h.val a).or (g.val a) := rfl

@[local simp] theorem proof_union_dom (h g : Heap 𝔸) : (union h g).dom = h.dom ∪ g.dom := rfl

theorem proof_union_val_left {h : Heap 𝔸} {a : 𝔸} {v : Val 𝔸} (e : h.val a = some v) (g : Heap 𝔸) :
    (union h g).val a = some v := by
  rw [proof_union_val, e]
  rfl

theorem proof_set_union (h g : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    (union h g).set l v = union (h.set l v) g := by
  refine ext_val (funext fun a => ?_)
  rw [set_val, proof_union_val, proof_union_val, set_val]
  by_cases e : a = l
  · rw [ite_eq_left e, ite_eq_left e]
    rfl
  · rw [ite_eq_right e, ite_eq_right e]

theorem proof_join_set {h g w : Heap 𝔸} (hj : Join h g w) {b : 𝔸} (hb : b ∉ g.dom) (v : Val 𝔸) :
    Join (h.set b v) g (w.set b v) := by
  obtain ⟨hd, rfl⟩ := hj
  refine ⟨?_, proof_set_union h g b v⟩
  rw [set_dom, Finset.disjoint_insert_left]
  exact ⟨hb, hd⟩

theorem proof_join_val {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} {v : Val 𝔸} (e : h.val l = some v) :
    w.val l = some v := by
  obtain ⟨_, rfl⟩ := hj
  exact proof_union_val_left e g

theorem proof_join_dom {h g w : Heap 𝔸} (hj : Join h g w) : w.dom = h.dom ∪ g.dom := by
  obtain ⟨_, rfl⟩ := hj
  rfl

theorem proof_not_mem_right {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∈ h.dom) : l ∉ g.dom :=
  Finset.disjoint_left.1 hj.1 hl

theorem proof_join_erase {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∈ h.dom) :
    Join (h.erase l) g (w.erase l) := by
  have hg := proof_not_mem_right hj hl
  obtain ⟨hd, rfl⟩ := hj
  refine ⟨hd.mono_left (Finset.erase_subset _ _), ext_val (funext fun a => ?_)⟩
  rw [proof_erase_val, proof_union_val, proof_union_val, proof_erase_val]
  by_cases e : a = l
  · rw [ite_eq_left e, ite_eq_left e, e, val_eq_none hg]
    rfl
  · rw [ite_eq_right e, ite_eq_right e]

theorem proof_single_val (l : 𝔸) (v : Val 𝔸) (a : 𝔸) :
    (single l v).val a = if a = l then some v else none := rfl

@[local simp] theorem proof_single_dom (l : 𝔸) (v : Val 𝔸) : (single l v).dom = {l} := rfl

theorem proof_erase_set {h : Heap 𝔸} {l : 𝔸} (hl : l ∉ h.dom) (v : Val 𝔸) : (h.set l v).erase l = h := by
  refine ext_val (funext fun a => ?_)
  rw [proof_erase_val, set_val]
  by_cases e : a = l
  · rw [ite_eq_left e, e, val_eq_none hl]
  · rw [ite_eq_right e, ite_eq_right e]

theorem proof_set_comm (h : Heap 𝔸) {l m : 𝔸} (hlm : l ≠ m) (v v' : Val 𝔸) :
    (h.set l v).set m v' = (h.set m v').set l v := by
  refine ext_val (funext fun a => ?_)
  rw [set_val, set_val, set_val, set_val]
  by_cases e : a = m
  · rw [ite_eq_left e, ite_eq_right (fun e' => hlm (e'.symm.trans e)), ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]

theorem proof_join_single {h : Heap 𝔸} {l : 𝔸} (hl : l ∉ h.dom) (v : Val 𝔸) :
    Join h (single l v) (h.set l v) := by
  refine ⟨?_, ext_val (funext fun a => ?_)⟩
  · rw [proof_single_dom, Finset.disjoint_singleton_right]
    exact hl
  · rw [set_val, proof_union_val, proof_single_val]
    by_cases e : a = l
    · rw [ite_eq_left e, ite_eq_left e, e, val_eq_none hl]
      rfl
    · rw [ite_eq_right e, ite_eq_right e]
      cases h.val a <;> rfl

variable [Infinite 𝔸]

theorem proof_supp_single (l : 𝔸) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (single l v) = insert l (supp v) := by
  rw [supp_eq, Val.supp_eq, proof_single_dom]
  ext b
  rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, mem_rng]
  refine or_congr Iff.rfl ⟨?_, fun hb => ⟨l, ?_⟩⟩
  · rintro ⟨a, e⟩
    rw [proof_single_val] at e
    by_cases ea : a = l
    · rw [ite_eq_left ea] at e
      obtain rfl := Option.some.inj e
      exact Finset.mem_singleton_self b
    · rw [ite_eq_right ea] at e
      cases e
  · rw [proof_single_val, ite_eq_left rfl]
    cases v with
    | num n => cases hb
    | name c => rw [Finset.mem_singleton.1 hb]

theorem proof_supp_set_fresh {h : Heap 𝔸} {l : 𝔸} (hl : l ∉ h.dom) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (h.set l v) = supp h ∪ insert l (supp v) := by
  rw [w1 _ _ _ (proof_join_single hl v), proof_supp_single]

theorem proof_supp_set_subset (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (h.set l v) ⊆ insert l (supp h ∪ supp v) := by
  refine supp_subset fun π hπ => ?_
  have hl : π l = l := hπ l (by simp)
  have hh : π • h = h := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
  have hv : π • v = v := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
  rw [proof_smul_set, hl, hh, hv]

theorem proof_supp_erase_subset (h : Heap 𝔸) (l : 𝔸) : supp (𝔸 := 𝔸) (h.erase l) ⊆ supp h := by
  rw [supp_eq, supp_eq]
  refine Finset.union_subset_union (Finset.erase_subset _ _) fun b hb => ?_
  obtain ⟨a, e⟩ := mem_rng.1 hb
  rw [proof_erase_val] at e
  by_cases ea : a = l
  · rw [ite_eq_left ea] at e
    cases e
  · rw [ite_eq_right ea] at e
    exact mem_rng.2 ⟨a, e⟩

end Heap

open Heap

variable [Infinite 𝔸]

theorem proof_supp_tick (v : Tick) : supp (𝔸 := 𝔸) v = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem proof_supp_bool (v : Bool) : supp (𝔸 := 𝔸) v = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem proof_step_read (l : 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.read, l⟩ w =
      (w.val l).map fun v => ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) := rfl

theorem proof_step_write (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (Tick.tick, w.set l v)} : Set (Res 𝔸 (Tick × Heap 𝔸)))
      else none := rfl

theorem proof_step_alloc (v : Val 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.alloc, v⟩ w =
      some ({o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) v ∧
        o = Res.mk {l} (l, w.set l v)} : Set (Res 𝔸 (𝔸 × Heap 𝔸))) :=
  rfl

theorem proof_step_free (l : 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.free, l⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (Tick.tick, w.erase l)} : Set (Res 𝔸 (Tick × Heap 𝔸)))
      else none := rfl

theorem proof_step_ch (t : Tick) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.ch, t⟩ w =
      some ({o | o = Res.mk ∅ (true, w) ∨ o = Res.mk ∅ (false, w)} :
        Set (Res 𝔸 (Bool × Heap 𝔸))) := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_mem_dom {π : FinPerm 𝔸} {l : 𝔸} {w : Heap 𝔸} : π l ∈ (π • w).dom ↔ l ∈ w.dom := by
  rw [smul_dom, FinPerm.mem_map, FinPerm.inv_apply_self]

theorem proof_heap_equivariant : (heapMachine 𝔸).Equivariant := by
  rintro π ⟨k, arg⟩ w
  cases k with
  | read =>
    revert arg
    intro (l : 𝔸)
    show (heapMachine 𝔸).step ⟨HKind.read, π l⟩ (π • w) =
      ((heapMachine 𝔸).step ⟨HKind.read, l⟩ w).map fun O => (fun x => π • x) '' O
    rw [proof_step_read, proof_step_read, smul_val, FinPerm.inv_apply_self]
    cases w.val l with
    | none => rfl
    | some v =>
      show some ({Res.mk ∅ (π • v, π • w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) =
        some ((fun x => π • x) '' ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))))
      rw [Set.image_singleton]
      rfl
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := arg
    show (heapMachine 𝔸).step ⟨HKind.write, (π l, π • v)⟩ (π • w) =
      ((heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ w).map fun O => (fun x => π • x) '' O
    rw [proof_step_write, proof_step_write]
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left (proof_smul_mem_dom.2 hl), ite_eq_left hl]
      show some ({Res.mk ∅ (Tick.tick, (π • w).set (π l) (π • v))} :
          Set (Res 𝔸 (Tick × Heap 𝔸))) =
        some ((fun x => π • x) '' ({Res.mk ∅ (Tick.tick, w.set l v)} : Set (Res 𝔸 (Tick × Heap 𝔸))))
      rw [Set.image_singleton, ← proof_smul_set]
      rfl
    · rw [ite_eq_right fun h => hl (proof_smul_mem_dom.1 h), ite_eq_right hl]
      rfl
  | alloc =>
    revert arg
    intro (arg : Val 𝔸)
    show (heapMachine 𝔸).step ⟨HKind.alloc, π • arg⟩ (π • w) =
      ((heapMachine 𝔸).step ⟨HKind.alloc, arg⟩ w).map fun O => (fun x => π • x) '' O
    rw [proof_step_alloc, proof_step_alloc]
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro ⟨l', hl'w, hl'v, rfl⟩
      rw [mem_supp_smul] at hl'w hl'v
      refine ⟨Res.mk {π⁻¹ l'} (π⁻¹ l', w.set (π⁻¹ l') arg), ⟨π⁻¹ l', hl'w, hl'v, rfl⟩, ?_⟩
      show Res.mk (({π⁻¹ l'} : Finset 𝔸).map π.toEmbedding) (π (π⁻¹ l'), π • w.set (π⁻¹ l') arg) = _
      rw [Finset.map_singleton, proof_smul_set, FinPerm.toEmbedding_apply, FinPerm.apply_inv_self]
    · rintro ⟨_, ⟨l, hlw, hlv, rfl⟩, rfl⟩
      refine ⟨π l, ?_, ?_, ?_⟩
      · rw [mem_supp_smul, FinPerm.inv_apply_self]
        exact hlw
      · rw [mem_supp_smul, FinPerm.inv_apply_self]
        exact hlv
      · show Res.mk (({l} : Finset 𝔸).map π.toEmbedding) (π l, π • w.set l arg) = _
        rw [Finset.map_singleton, proof_smul_set, FinPerm.toEmbedding_apply]
  | free =>
    revert arg
    intro (l : 𝔸)
    show (heapMachine 𝔸).step ⟨HKind.free, π l⟩ (π • w) =
      ((heapMachine 𝔸).step ⟨HKind.free, l⟩ w).map fun O => (fun x => π • x) '' O
    rw [proof_step_free, proof_step_free]
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left (proof_smul_mem_dom.2 hl), ite_eq_left hl]
      show some ({Res.mk ∅ (Tick.tick, (π • w).erase (π l))} : Set (Res 𝔸 (Tick × Heap 𝔸))) =
        some ((fun x => π • x) '' ({Res.mk ∅ (Tick.tick, w.erase l)} : Set (Res 𝔸 (Tick × Heap 𝔸))))
      rw [Set.image_singleton, ← proof_smul_erase]
      rfl
    · rw [ite_eq_right fun h => hl (proof_smul_mem_dom.1 h), ite_eq_right hl]
      rfl
  | ch =>
    revert arg
    intro (arg : Tick)
    show (heapMachine 𝔸).step ⟨HKind.ch, arg⟩ (π • w) =
      ((heapMachine 𝔸).step ⟨HKind.ch, arg⟩ w).map fun O => (fun x => π • x) '' O
    rw [proof_step_ch, proof_step_ch]
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem proof_heap_noInvent : (heapMachine 𝔸).NoInvent := by
  rintro ⟨k, arg⟩ w
  rw [ActSig.supp_act]
  cases k with
  | read =>
    revert arg
    intro (l : 𝔸) O hstep o ho
    change (heapMachine 𝔸).step ⟨HKind.read, l⟩ w = some O at hstep
    rw [proof_step_read] at hstep
    cases e : w.val l with
    | none => rw [e] at hstep; cases hstep
    | some v =>
      rw [e] at hstep
      obtain rfl := Option.some.inj hstep
      obtain rfl := Set.mem_singleton_iff.1 ho
      show supp (𝔸 := 𝔸) (Res.mk ∅ ((v, w) : Val 𝔸 × Heap 𝔸)) ⊆ _ ∪ supp w
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod]
      exact Finset.union_subset ((supp_val_subset e).trans Finset.subset_union_right)
        Finset.subset_union_right
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := arg
    intro O hstep o ho
    change (heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ w = some O at hstep
    rw [proof_step_write] at hstep
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left hl] at hstep
      obtain rfl := Option.some.inj hstep
      obtain rfl := Set.mem_singleton_iff.1 ho
      show supp (𝔸 := 𝔸) (Res.mk ∅ ((Tick.tick, w.set l v) : Tick × Heap 𝔸)) ⊆
        supp ((l, v) : 𝔸 × Val 𝔸) ∪ supp w
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, proof_supp_tick, Finset.empty_union, supp_prod,
        supp_name]
      intro a ha
      have := proof_supp_set_subset w l v ha
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at this ⊢
      tauto
    · rw [ite_eq_right hl] at hstep
      cases hstep
  | alloc =>
    revert arg
    intro (v : Val 𝔸) O hstep o ho
    change (heapMachine 𝔸).step ⟨HKind.alloc, v⟩ w = some O at hstep
    rw [proof_step_alloc] at hstep
    obtain rfl := Option.some.inj hstep
    obtain ⟨l, hlw, hlv, rfl⟩ := ho
    show supp (𝔸 := 𝔸) (Res.mk {l} ((l, w.set l v) : 𝔸 × Heap 𝔸)) ⊆ supp v ∪ supp w
    rw [Res.supp_mk, supp_prod, supp_name]
    intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at ha
    have := proof_supp_set_subset w l v
    rcases ha.1 with h | h
    · exact (ha.2 h).elim
    · have h' := this h
      simp only [Finset.mem_union, Finset.mem_insert] at h' ⊢
      tauto
  | free =>
    revert arg
    intro (l : 𝔸) O hstep o ho
    change (heapMachine 𝔸).step ⟨HKind.free, l⟩ w = some O at hstep
    rw [proof_step_free] at hstep
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left hl] at hstep
      obtain rfl := Option.some.inj hstep
      obtain rfl := Set.mem_singleton_iff.1 ho
      show supp (𝔸 := 𝔸) (Res.mk ∅ ((Tick.tick, w.erase l) : Tick × Heap 𝔸)) ⊆ _ ∪ supp w
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, proof_supp_tick, Finset.empty_union]
      exact (proof_supp_erase_subset w l).trans Finset.subset_union_right
    · rw [ite_eq_right hl] at hstep
      cases hstep
  | ch =>
    revert arg
    intro (t : Tick) O hstep o ho
    change (heapMachine 𝔸).step ⟨HKind.ch, t⟩ w = some O at hstep
    rw [proof_step_ch] at hstep
    obtain rfl := Option.some.inj hstep
    rcases ho with rfl | rfl <;>
      show supp (𝔸 := 𝔸) (Res.mk ∅ ((_, w) : Bool × Heap 𝔸)) ⊆ _ ∪ supp w <;>
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, proof_supp_bool, Finset.empty_union] <;>
      exact Finset.subset_union_right

theorem proof_read_ne_none {l : 𝔸} {h : Heap 𝔸} (h0 : (heapMachine 𝔸).step ⟨HKind.read, l⟩ h ≠ none) :
    ∃ v, h.val l = some v := by
  rw [proof_step_read] at h0
  cases e : h.val l with
  | none => rw [e] at h0; exact (h0 rfl).elim
  | some v => exact ⟨v, rfl⟩

theorem proof_read_mem {l : 𝔸} {w w' : Heap 𝔸} {v b : Val 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))} (e : w.val l = some v)
    (hstep : (heapMachine 𝔸).step ⟨HKind.read, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = v ∧ w' = w := by
  rw [proof_step_read, e] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨rfl, rfl, rfl⟩

theorem proof_localAct_read (l : 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.read, l⟩ where
  safe := fun {h g w} h0 hj => by
    obtain ⟨v, e⟩ := proof_read_ne_none h0
    rw [proof_step_read, proof_join_val hj e]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ h0 hj hstep hmem hsub _ _ => by
    obtain ⟨v, e⟩ := proof_read_ne_none h0
    obtain ⟨-, -, rfl⟩ := proof_read_mem (proof_join_val hj e) hstep hmem hsub
    exact ⟨h, hj⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨v, e⟩ := proof_read_ne_none h0
    obtain ⟨rfl, rfl, rfl⟩ := proof_read_mem (proof_join_val hj e) hstep hmem hsub
    obtain rfl := join_cancel hj hj'
    refine ⟨w₂, _, hj₂, (proof_step_read l w₂).trans (by rw [proof_join_val hj₂ e]; rfl), ?_⟩
    exact Set.mem_singleton _

theorem proof_write_ne_none {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸}
    (h0 : (heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ h ≠ none) : l ∈ h.dom := by
  rw [proof_step_write] at h0
  by_contra hl
  exact h0 (ite_eq_right hl)

theorem proof_write_mem {l : 𝔸} {w w' : Heap 𝔸} {v : Val 𝔸} {b : Tick} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Tick × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = Tick.tick ∧ w' = w.set l v := by
  rw [proof_step_write, ite_eq_left hl] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨rfl, rfl, rfl⟩

omit [Infinite 𝔸] in
theorem proof_mem_dom_left {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∈ h.dom) : l ∈ w.dom := by
  rw [proof_join_dom hj]
  exact Finset.mem_union_left _ hl

theorem proof_localAct_write (l : 𝔸) (v : Val 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.write, (l, v)⟩ where
  safe := fun {h g w} h0 hj => by
    rw [proof_step_write, ite_eq_left (proof_mem_dom_left hj (proof_write_ne_none h0))]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ h0 hj hstep hmem hsub _ _ => by
    have hl := proof_write_ne_none h0
    obtain ⟨-, -, rfl⟩ := proof_write_mem (proof_mem_dom_left hj hl) hstep hmem hsub
    exact ⟨h.set l v, proof_join_set hj (proof_not_mem_right hj hl) v⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    have hl := proof_write_ne_none h0
    obtain ⟨rfl, rfl, rfl⟩ := proof_write_mem (proof_mem_dom_left hj hl) hstep hmem hsub
    obtain rfl := join_cancel hj' (proof_join_set hj (proof_not_mem_right hj hl) v)
    refine ⟨w₂.set l v, _, proof_join_set hj₂ (proof_not_mem_right hj₂ hl) v,
      (proof_step_write l v w₂).trans (ite_eq_left (proof_mem_dom_left hj₂ hl)), ?_⟩
    exact Set.mem_singleton _

theorem proof_alloc_mem {w w' : Heap 𝔸} {v : Val 𝔸} {b : 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (hstep : (heapMachine 𝔸).step ⟨HKind.alloc, v⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) (hdv : Disjoint B (supp v)) (hdw : Disjoint B (supp w)) :
    B = {b} ∧ b ∉ supp w ∧ b ∉ supp v ∧ w' = w.set b v := by
  rw [proof_step_alloc] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨l, hlw, hlv, e⟩ := hmem
  obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 e.symm
  obtain ⟨rfl, rfl⟩ : π l = b ∧ π • w.set l v = w' := Prod.mk.inj hπ
  have hsupp : supp (𝔸 := 𝔸) (l, w.set l v) = insert l (supp w ∪ supp v) := by
    rw [supp_prod, supp_name, proof_supp_set_fresh fun hin => hlw (dom_subset_supp w hin)]
    ext a
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hb : π l ∈ B := ((hfix l (by rw [hsupp]; exact Finset.mem_insert_self _ _)).2).1
    (Finset.mem_singleton_self l)
  have hw : π • w = w := smul_eq_of_fixes_supp fun a ha =>
    (hfix a (by rw [hsupp]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))).1
      fun hin => hlw (Finset.mem_singleton.1 hin ▸ ha)
  have hv : π • v = v := smul_eq_of_fixes_supp fun a ha =>
    (hfix a (by rw [hsupp]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))).1
      fun hin => hlv (Finset.mem_singleton.1 hin ▸ ha)
  have hbw : π l ∉ supp w := fun hin => Finset.disjoint_left.1 hdw hb hin
  have hbv : π l ∉ supp v := fun hin => Finset.disjoint_left.1 hdv hb hin
  have hw' : π • w.set l v = w.set (π l) v := by rw [proof_smul_set, hw, hv]
  refine ⟨?_, hbw, hbv, hw'⟩
  refine Finset.Subset.antisymm (fun a ha => ?_) (Finset.singleton_subset_iff.2 hb)
  have := hsub ha
  rw [hw', supp_prod, supp_name, proof_supp_set_fresh fun hin => hbw (dom_subset_supp w hin)] at this
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at this
  rw [Finset.mem_singleton]
  rcases this with h | h | h | h
  · exact h
  · exact (Finset.disjoint_left.1 hdw ha h).elim
  · exact h
  · exact (Finset.disjoint_left.1 hdv ha h).elim

theorem proof_supp_alloc (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (⟨HKind.alloc, v⟩ : (heapSig 𝔸).Act) = supp v :=
  ActSig.supp_act _

theorem proof_localAct_alloc (v : Val 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.alloc, v⟩ where
  safe := fun _ _ => by
    rw [proof_step_alloc]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ _ hj hstep hmem hsub hda hdw => by
    rw [proof_supp_alloc] at hda
    obtain ⟨-, hb, -, rfl⟩ := proof_alloc_mem hstep hmem hsub hda hdw
    refine ⟨h.set _ v, proof_join_set hj (fun hin => hb (dom_subset_supp w ?_)) v⟩
    rw [proof_join_dom hj]
    exact Finset.mem_union_right _ hin
  move := fun {h g w} _ B b _ h' g₂ w₂ _ hj hstep hmem hsub hda hdw hj' hj₂ hd => by
    rw [proof_supp_alloc] at hda
    obtain ⟨rfl, hb, hbv, rfl⟩ := proof_alloc_mem hstep hmem hsub hda hdw
    rw [Heap.w1 _ _ _ hj, Finset.mem_union, not_or] at hb
    have hbg : b ∉ g.dom := fun hin => hb.2 (dom_subset_supp g hin)
    have hbg₂ : b ∉ supp g₂ := fun hin =>
      Finset.disjoint_left.1 hd (Finset.mem_singleton_self b) hin
    obtain rfl := join_cancel hj' (proof_join_set hj hbg v)
    refine ⟨w₂.set b v, _, proof_join_set hj₂ (fun hin => hbg₂ (dom_subset_supp g₂ hin)) v,
      proof_step_alloc v w₂, b, ?_, hbv, rfl⟩
    rw [Heap.w1 _ _ _ hj₂, Finset.mem_union, not_or]
    exact ⟨hb.1, hbg₂⟩

theorem proof_free_ne_none {l : 𝔸} {h : Heap 𝔸}
    (h0 : (heapMachine 𝔸).step ⟨HKind.free, l⟩ h ≠ none) : l ∈ h.dom := by
  rw [proof_step_free] at h0
  by_contra hl
  exact h0 (ite_eq_right hl)

theorem proof_free_mem {l : 𝔸} {w w' : Heap 𝔸} {b : Tick} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Tick × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (heapMachine 𝔸).step ⟨HKind.free, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = Tick.tick ∧ w' = w.erase l := by
  rw [proof_step_free, ite_eq_left hl] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨rfl, rfl, rfl⟩

theorem proof_localAct_free (l : 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.free, l⟩ where
  safe := fun {h g w} h0 hj => by
    rw [proof_step_free, ite_eq_left (proof_mem_dom_left hj (proof_free_ne_none h0))]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ h0 hj hstep hmem hsub _ _ => by
    have hl := proof_free_ne_none h0
    obtain ⟨-, -, rfl⟩ := proof_free_mem (proof_mem_dom_left hj hl) hstep hmem hsub
    exact ⟨h.erase l, proof_join_erase hj hl⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    have hl := proof_free_ne_none h0
    obtain ⟨rfl, rfl, rfl⟩ := proof_free_mem (proof_mem_dom_left hj hl) hstep hmem hsub
    obtain rfl := join_cancel hj' (proof_join_erase hj hl)
    refine ⟨w₂.erase l, _, proof_join_erase hj₂ hl,
      (proof_step_free l w₂).trans (ite_eq_left (proof_mem_dom_left hj₂ hl)), ?_⟩
    exact Set.mem_singleton _

theorem proof_heap_localAct : ∀ a : (heapSig 𝔸).Act, (heapMachine 𝔸).LocalAct a := by
  rintro ⟨k, arg⟩
  cases k with
  | read => exact proof_localAct_read (arg : 𝔸)
  | write => exact proof_localAct_write (arg : 𝔸 × Val 𝔸).1 (arg : 𝔸 × Val 𝔸).2
  | alloc => exact proof_localAct_alloc (arg : Val 𝔸)
  | free => exact proof_localAct_free (arg : 𝔸)
  | ch => exact (heapSched (𝔸 := 𝔸)).localAct

end SSA
