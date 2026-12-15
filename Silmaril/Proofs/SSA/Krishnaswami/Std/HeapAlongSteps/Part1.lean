module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlongSteps.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem proof_set_eq_self {h : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : h.val l = some v) : h.set l v = h := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.set_val]
  by_cases ea : a = l
  · rw [ite_eq_left ea, ea, e]
  · rw [ite_eq_right ea]

omit [Infinite 𝔸] in
theorem proof_set_set (h : Heap 𝔸) (l : 𝔸) (v v' : Val 𝔸) : (h.set l v).set l v' = h.set l v' := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.set_val, Heap.set_val, Heap.set_val]
  by_cases ea : a = l
  · rw [ite_eq_left ea, ite_eq_left ea]
  · rw [ite_eq_right ea, ite_eq_right ea, ite_eq_right ea]

omit [Infinite 𝔸] in
theorem proof_erase_set_eq (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) : (h.set l v).erase l = h.erase l := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.erase_val, Heap.erase_val, Heap.set_val]
  by_cases ea : a = l
  · rw [ite_eq_left ea, ite_eq_left ea]
  · rw [ite_eq_right ea, ite_eq_right ea, ite_eq_right ea]

omit [Infinite 𝔸] in
theorem proof_set_erase {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) :
    (w.erase l).set l v = w := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.set_val, Heap.erase_val]
  by_cases ea : a = l
  · rw [ite_eq_left ea, ea, e]
  · rw [ite_eq_right ea, ite_eq_right ea]

omit [Infinite 𝔸] in
theorem proof_join_erase_single {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) :
    Join (w.erase l) (Heap.single l v) w := by
  have hj := Heap.join_single (h := w.erase l) (l := l) (by simp) v
  rwa [proof_set_erase e] at hj

omit [Infinite 𝔸] in
theorem proof_of_join_single {w₀ w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸}
    (hj : Join w₀ (Heap.single l v) w) :
    w.val l = some v ∧ l ∉ w₀.dom ∧ w = w₀.set l v ∧ w₀ = w.erase l := by
  have hl : l ∉ w₀.dom :=
    Heap.not_mem_right (join_comm hj) (Finset.mem_singleton_self l)
  have hw : w = w₀.set l v := join_func hj (Heap.join_single hl v)
  subst hw
  exact ⟨by rw [Heap.set_val, ite_eq_left rfl], hl, rfl, (Heap.erase_set hl v).symm⟩

theorem proof_mt_step (f : SEOp) (v : (asig 𝔸).Arg f) (w : Heap 𝔸) :
    (model 𝔸).Mt.step ⟨.inl f, v⟩ w = (mach 𝔸).step ⟨f, v⟩ w :=
  Machine.only_step_of (M := (mach 𝔸).withGhost (Ref.TyDen (base 𝔸)))
    (𝒜 := Machine.TStep 𝔸 (asig 𝔸) (Ref.TyDen (base 𝔸)) (Heap 𝔸))
    (a := ActSig.Act.mk (S := (model 𝔸).sig) (.inl f) v) trivial w

theorem proof_supp_allocA (v : Val 𝔸) : supp (𝔸 := 𝔸) (allocA v) = supp v :=
  ActSig.supp_act _

theorem proof_step_read_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : Val 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (readA l)) w B (Tree.ret x) w' ↔
      w.val l = some x ∧ B = ∅ ∧ w' = w := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := Machine.step_op_iff.1 hs
    obtain rfl := Tree.ret_inj hx
    have hstep' : (mach 𝔸).step ⟨SEOp.read, l⟩ w = some O :=
      (proof_mt_step SEOp.read l w).symm.trans hstep
    obtain ⟨v, e⟩ := read_ne_none (by rw [hstep']; exact Option.some_ne_none _)
    obtain ⟨hB, hb, hw⟩ := read_mem e hstep' hmem hsub
    exact ⟨e.trans (congrArg some hb.symm), hB, hw⟩
  · rintro ⟨e, hB, hw⟩
    rw [hB, hw]
    have e' : (mach 𝔸).step ⟨SEOp.read, l⟩ w = some {Res.mk ∅ (x, w)} := by
      rw [step_read, e]
      rfl
    exact Machine.step_op_iff.2 ⟨_, x, (proof_mt_step SEOp.read l w).trans e', Set.mem_singleton _,
      Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

theorem proof_step_write_iff {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (writeA l v)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.set l v := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := Machine.step_op_iff.1 hs
    have hstep' : (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = some O :=
      (proof_mt_step SEOp.write (l, v) w).symm.trans hstep
    have hl := write_ne_none (by rw [hstep']; exact Option.some_ne_none _)
    exact ⟨hl, write_mem hl hstep' hmem hsub⟩
  · rintro ⟨hl, rfl, rfl⟩
    have e' : (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w =
        some {Res.mk ∅ (PUnit.unit, w.set l v)} := by
      rw [step_write, ite_eq_left hl]
      rfl
    exact Machine.step_op_iff.2 ⟨_, PUnit.unit, (proof_mt_step SEOp.write (l, v) w).trans e',
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl⟩

theorem proof_step_alloc_iff {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (allocA v)) w B (Tree.ret x) w' ↔
      B = {x} ∧ x ∉ supp w ∧ x ∉ supp v ∧ w' = w.set x v := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, hda, hdw, hx⟩ := Machine.step_op_iff.1 hs
    obtain rfl := Tree.ret_inj hx
    have hstep' : (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = some O :=
      (proof_mt_step SEOp.alloc v w).symm.trans hstep
    rw [proof_supp_allocA] at hda
    exact alloc_mem hstep' hmem hsub hda hdw
  · rintro ⟨rfl, hxw, hxv, rfl⟩
    refine Machine.step_op_iff.2 ⟨_, x, (proof_mt_step SEOp.alloc v w).trans (step_alloc v w),
      ⟨x, hxw, hxv, rfl⟩, singleton_subset_supp_pair x _, ?_,
      Finset.disjoint_singleton_left.2 hxw, rfl⟩
    rw [proof_supp_allocA]
    exact Finset.disjoint_singleton_left.2 hxv

theorem proof_step_free_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (freeA l)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.erase l := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := Machine.step_op_iff.1 hs
    have hstep' : (mach 𝔸).step ⟨SEOp.free, l⟩ w = some O :=
      (proof_mt_step SEOp.free l w).symm.trans hstep
    have hl := free_ne_none (by rw [hstep']; exact Option.some_ne_none _)
    exact ⟨hl, free_mem hl hstep' hmem hsub⟩
  · rintro ⟨hl, rfl, rfl⟩
    have e' : (mach 𝔸).step ⟨SEOp.free, l⟩ w = some {Res.mk ∅ (PUnit.unit, w.erase l)} := by
      rw [step_free, ite_eq_left hl]
      rfl
    exact Machine.step_op_iff.2 ⟨_, PUnit.unit, (proof_mt_step SEOp.free l w).trans e',
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl⟩

omit [Infinite 𝔸] in
theorem proof_smul_ptAny_set {π : FinPerm 𝔸} {l : 𝔸} (hl : π l = l) :
    π • {h : Heap 𝔸 | ∃ v, h = Heap.single l v} = {h | ∃ v, h = Heap.single l v} := by
  have hl' : π⁻¹ l = l := by rw [← hl, FinPerm.inv_apply_self, hl]
  ext h
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨π • v, ?_⟩
    rw [← hl, ← Heap.smul_single, ← hv, smul_inv_smul]
  · rintro ⟨v, rfl⟩
    exact ⟨π⁻¹ • v, by rw [Heap.smul_single, hl']⟩

theorem proof_smul_ptF (π : FinPerm 𝔸) (l : 𝔸) (v : Val 𝔸) : π • ptF l v = ptF (π l) (π • v) := by
  ext a : 2
  rw [Fam.smul_sat]
  show π • ({Heap.single l v} : Set (Heap 𝔸)) = {Heap.single (π l) (π • v)}
  rw [Set.smul_set_singleton, Heap.smul_single]

theorem proof_supp_ptValF (l : 𝔸) : supp (𝔸 := 𝔸) (ptValF l) ⊆ {l} :=
  supp_subset fun π hπ => by
    ext v : 2
    rw [Fam.smul_sat]
    show π • ({Heap.single l (π⁻¹ • v)} : Set (Heap 𝔸)) = {Heap.single l v}
    rw [Set.smul_set_singleton, Heap.smul_single, hπ l (Finset.mem_singleton_self l),
      smul_inv_smul]

theorem proof_supp_single_subset (l : 𝔸) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (Heap.single l v) ⊆ supp (ptF l v) :=
  supp_subset fun π hπ => by
    have h : π • ptF l v = ptF l v := smul_eq_of_fixes_supp hπ
    have h2 : (ptF (π l) (π • v)).sat PUnit.unit = (ptF l v).sat PUnit.unit := by
      rw [← proof_smul_ptF, h]
    rw [Heap.smul_single]
    exact Set.singleton_eq_singleton_iff.1 h2

theorem proof_ptValF_functional (l : 𝔸) : (ptValF l).Functional := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ hj₁ hj₂ hp₁ hp₂
  obtain rfl : p₁ = Heap.single l a₁ := hp₁
  obtain rfl : p₂ = Heap.single l a₂ := hp₂
  exact Option.some.inj ((proof_of_join_single hj₁).1.symm.trans (proof_of_join_single hj₂).1)

theorem proof_step_new_iff {w w' : Heap 𝔸} {B : Finset 𝔸} {x : 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (newA' 𝔸)) w B (Tree.ret x) w' ↔
      B = {x} ∧ x ∉ supp w ∧ w' = w := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, hdw, hx⟩ := Machine.step_op_iff.1 hs
    obtain rfl := Tree.ret_inj hx
    rw [Machine.withGhostT_step_new] at hstep
    obtain rfl := Option.some.inj hstep
    obtain ⟨hww, hB, hxw⟩ := newSet_mk (𝔸 := 𝔸) hmem hsub hdw
    exact ⟨hB, hxw, hww⟩
  · rintro ⟨hB, hxw, hw⟩
    rw [hB, hw]
    refine Machine.step_op_iff.2 ⟨_, x, Machine.withGhostT_step_new w, ⟨x, hxw, rfl⟩,
      singleton_subset_supp_pair x _, ?_, Finset.disjoint_singleton_left.2 hxw, rfl⟩
    rw [supp_newA]
    exact Finset.disjoint_empty_right _

theorem proof_step_inhale_pt_iff {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (inhaleA .unit (ptF l v))) w B (Tree.ret x) w' ↔
      Join w (Heap.single l v) w' ∧ B = ∅ := by
  have hsupp : supp (𝔸 := 𝔸) (PUnit.unit, Heap.single l v) \ supp (ptF l v) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, supp_prod, supp_punit, Finset.empty_union]
    exact proof_supp_single_subset l v
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, hda, hdw, hx⟩ := Machine.step_op_iff.1 hs
    rw [Machine.withGhostT_step_inhale] at hstep
    obtain rfl := Option.some.inj hstep
    rw [ActSig.supp_act] at hda
    obtain ⟨p, hp, hjp, hB⟩ := inhaleSet_mk (A := (model 𝔸).ty .unit) Heap.w1 hmem hsub
      (Finset.disjoint_union_right.2 ⟨hdw, hda⟩)
    obtain rfl : p = Heap.single l v := hp
    exact ⟨hjp, hB.trans hsupp⟩
  · rintro ⟨hj, rfl⟩
    refine Machine.step_op_iff.2 ⟨_, PUnit.unit, Machine.withGhostT_step_inhale _ w,
      ⟨PUnit.unit, Heap.single l v, w', rfl, hj, ?_, ?_⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩
    · rw [hsupp]
      exact Finset.disjoint_empty_left _
    · rw [hsupp]
      rfl

theorem proof_step_observe_ptVal_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : Val 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (observeA (.base .val) (ptValF l))) w B (Tree.ret x) w' ↔
      w.val l = some x ∧ B = ∅ ∧ w' = w := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := Machine.step_op_iff.1 hs
    obtain rfl := Tree.ret_inj hx
    rw [Machine.withGhostT_step_observe (proof_ptValF_functional l)] at hstep
    obtain rfl := orFault_eq_some hstep
    have hmem' := hmem
    obtain ⟨a, w₀, p, hj, hp, -⟩ := hmem'
    obtain rfl : p = Heap.single l a := hp
    rw [observeSet_eq (proof_ptValF_functional l) hj rfl Heap.w1] at hmem
    obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact ⟨(proof_of_join_single hj).1, rfl, rfl⟩
  · rintro ⟨e, hB, hw⟩
    rw [hB, hw]
    exact Machine.step_op_iff.2 ⟨_, x,
      Machine.withGhostT_step_observe_of Heap.w1 (proof_ptValF_functional l) (proof_join_erase_single e) rfl,
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl⟩

end Std

end SSA
