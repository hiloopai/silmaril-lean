module

public import Silmaril.SSA.RALockTranslation.Collision.Defs

/-! A fresh allocation can collide with a pointer received later.
A new counterexample on Neel Krishnaswami's heap thread machines,
parallel §§8.7–8. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

omit [Infinite A] in
theorem supports_privateFresh : Supports (↑(∅ : Finset A) : Set A) (privateFresh A) := by
  refine supports_set ?_
  rintro π _ ⟨v, h⟩ ⟨b, rfl, ne⟩
  refine ⟨π b, Heap.smul_single π b _, ?_⟩
  exact (smul_left_cancel_iff π).not.mpr ne

omit [Infinite A] in
private theorem supports_one : Supports (↑(∅ : Finset A) : Set A) (allocateOne A) :=
  Tree.supports_op fun _ _ => rfl

private theorem family_bound (x : A) : supp (heapFamily (cellInv x)) ⊆ {x} := by
  apply supp_subset
  intro π hp
  ext u : 2
  exact supports_guard (cellInv x) π hp

/-- The code needs only the protected address. -/
theorem supports_allocateThenTake (x : A) :
    Supports (↑({x} : Finset A) : Set A) (allocateThenTake x) := by
  have hs : Supports (↑(∅ : Finset A) : Set A) (trackedBody (allocateOne A)) :=
    Tree.mapSig_supports (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) supports_one
  have ht := supports_trackedSection (heapFamily (cellInv x)) (supports_headRead x)
  rw [Finset.union_eq_right.mpr (family_bound x)] at ht
  have h := Tree.supports_bind (d := fun _ => trackedSection (heapFamily (cellInv x)) (headRead x))
    hs (fun π hp _ => ht π hp)
  rwa [Finset.coe_empty, Set.empty_union] at h

private def newCell (K : Finset A) : Set (A × (Heap A × Kn A)) :=
  {z | z.2 = (Heap.single z.1 (.num 1), Kn.some K) ∧ z.1 ∉ K}

omit [Infinite A] in
private theorem supports_newCell (K : Finset A) : Supports (↑K : Set A) (newCell K) := by
  refine supports_set ?_
  rintro π hp ⟨b, p⟩ ⟨hh, hn⟩
  change p = (Heap.single b (.num 1), Kn.some K) at hh
  subst p
  refine ⟨Prod.ext (Heap.smul_single π b _) (Kn.supports_some K π hp), fun hb => ?_⟩
  exact hn (π.injective (hp (π b) hb) ▸ hb)

private theorem alloc_known (K : Finset A) :
    (tracked A).Triple (trackedBody (allocateOne A)) {(Heap.empty, Kn.some K)} (newCell K) := by
  erw [trackedBody, allocateOne, Tree.mapSig_op]
  refine Triple.op ?_
  rintro _ rfl ⟨f, _⟩ ⟨h, _⟩ hj
  obtain ⟨hj, rfl, rfl⟩ := known_join_some.mp hj
  obtain rfl := join_func (join_comm (join_emp f)) hj
  obtain ⟨O, ho⟩ := Option.ne_none_iff_exists'.mp (show
      (heapMachine A).step ⟨.alloc, .num 1⟩ f ≠ none by rw [SSA.step_alloc]; exact Option.some_ne_none _)
  refine ⟨keepSet O (Kn.some K), ?_, fun o hm => ?_⟩
  · change ((heapMachine A).step ⟨.alloc, .num 1⟩ f).map (fun S => keepSet (A := A) S (Kn.some K)) = _
    rw [ho]
    rfl
  obtain ⟨C, ⟨b, w, k⟩, rfl, fresh⟩ := Res.exists_rep_disjoint o (supp f ∪ K)
  rw [← Res.mk_inter_supp] at hm ⊢
  obtain ⟨mem, rfl⟩ := keep_project hm
  let B := C ∩ supp (b, w, Kn.some K)
  have hK : Disjoint B K := (fresh.mono_left Finset.inter_subset_left).mono_right Finset.subset_union_right
  have hf : Disjoint B (supp f) := (fresh.mono_left Finset.inter_subset_left).mono_right Finset.subset_union_left
  have sub : B ⊆ supp (b, w) := by
    intro a ha
    have hh := (Finset.mem_inter.mp ha).2
    rw [supp_prod, supp_knownState, ← Finset.union_assoc, ← supp_prod] at hh
    exact (Finset.mem_union.mp hh).resolve_right (Finset.disjoint_left.mp hK ha)
  obtain ⟨eq, hn, _, rfl⟩ := SSA.alloc_mem ho mem sub (by rw [Val.supp_num]; simp) hf
  change B = {b} at eq
  have hb : b ∉ K := Finset.disjoint_left.mp hK (eq.symm ▸ Finset.mem_singleton_self b)
  refine ⟨B, b, (_, Kn.some K), (_, Kn.some K), rfl, ?_, ⟨K, supports_newCell K, hK⟩,
    known_join_some.mpr ⟨join_comm (Heap.join_single (fun hz => hn (Heap.dom_subset_supp f hz)) _), rfl, rfl⟩,
    rfl, hb⟩
  rw [supp_knownNone]
  exact hf

private theorem read_after_alloc (x b : A) (K : Finset A) (hn : b ∉ K) :
    (tracked A).Triple (trackedSection (heapFamily (cellInv x)) (headRead x))
      {(Heap.single b (.num 1), Kn.some K)} (knPost (privateFresh A)) := by
  let I : HInv A (Val A) := cellInv x
  let p := Heap.single b (.num 1)
  refine (tracked_at_iff p K (heapFamily_determinate I) (supports_headRead x) supports_privateFresh).mpr ?_
  have hq : Supports (↑(∅ ∪ {x} : Finset A) : Set A) (starPost (privateFresh A) (guard I)) := by
    rw [Finset.coe_union]
    exact supports_starPost supports_privateFresh (supports_guard I)
  refine LocalAct.triple Heap.w1 (heap_localAct _) hq ?_
  rintro w ⟨_, k, rfl, ⟨hk, hd⟩, j⟩
  have hx := (hk x).mpr rfl
  have bh : b ∈ p.dom := by simp [p]
  have bx : b ≠ x := fun h => Heap.not_mem_right j bh (h ▸ (k.hdom x).mpr hx)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hx
  have ne : v ≠ .name b := by
    intro h
    subst v
    have kb : b ∈ supp k := Heap.supp_val_subset hv (by simp [Val.supp_name])
    have notF : b ∉ supp (heapFamily I) := fun a => bx (Finset.mem_singleton.mp (family_bound x a))
    exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨kb, by simp [hn, notF]⟩)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Heap.dom_subset_supp _ bh)))
  have e := Heap.join_val (join_comm j) hv
  refine ⟨by rw [SSA.step_read, e]; exact Option.some_ne_none _, ?_⟩
  intro O B z u ho hm hb _ _
  obtain ⟨_, rfl, rfl⟩ := SSA.read_mem e ho hm hb
  exact ⟨p, k, ⟨b, rfl, ne⟩, hk, j⟩

/-- Even with *every* initial known set, the fresh private address
cannot appear as a hidden pointer in the subsequent take. -/
theorem allocation_known (x : A) :
    (tracked A).Triple (allocateThenTake x) (kn {Heap.empty}) (knPost (privateFresh A)) := by
  rintro ⟨p, _⟩ ⟨rfl, K, rfl⟩
  have hs : Supports (↑(∅ : Finset A) : Set A) (trackedBody (allocateOne A)) :=
    Tree.mapSig_supports (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) supports_one
  refine Triple.bind (withKnown_equivariant heap_equivariant) hs (supports_newCell K)
    (supports_knPost supports_privateFresh) (alloc_known K) ?_ _ rfl
  rintro b w ⟨hw, hn⟩
  exact read_after_alloc x b K hn w hw

omit [Infinite A] in
theorem plain_allocateThenTake (x : A) :
    plain (allocateThenTake x) = (embed A (Heap A) One (allocateOne A)).bind
      fun _ => heapSection (heapFamily (cellInv x)) (headRead x) := by
  unfold plain allocateThenTake
  erw [Tree.mapSig_bind]
  change (plain (trackedBody (allocateOne A))).bind (fun _ => plain (trackedSection _ _)) = _
  rw [plain_body, plain_section]

/-- The two blocks are balanced and need no free actions. -/
theorem allocation_plan (l τ x : A) (retire : Bool) :
    Plan (cellRegistry l x) τ retire ∅ (fun _ => ∅) (plain (allocateThenTake x))
      (reservedAllocateThenTake l τ x) := by
  rw [plain_allocateThenTake]
  let g := cellRegistry l x
  have b := Plan.block (g := g) (τ := τ) (retire := retire) [] [] ∅ ∅
    (by simp) (by simp) (by simp) (by simp) rfl (supports_one (A := A))
    (fun _ => Acts.op (by intro e; cases e))
  have r := Plan.block (g := g) (τ := τ) (retire := retire) [()] [()] ∅ ∅
    (by simp) (by simp) (by simp) (by simp) rfl (supports_headRead x)
    (fun _ => Acts.op (by intro e; cases e))
  obtain ⟨t, ht⟩ := (plan_source r).2
  obtain ⟨s, hs⟩ := (plan_target r).2
  exact b.bind (fun π h _ => ht π h) (fun π h _ => hs π h) (fixed_reserves g ∅) (fun _ => r)

/-- A single fixed domain and a singleton support bound on the
invariant leave its stored names unbounded. -/
theorem cell_hidden (x : A) (D : Finset A) :
    ∃ k ∈ guard (cellInv x), ¬ supp k ⊆ D ∪ supp (heapFamily (cellInv x)) := by
  obtain ⟨b, hn⟩ := Finset.exists_notMem (D ∪ supp (heapFamily (cellInv x)))
  refine ⟨Heap.single x (.name b), ?_, fun h => hn (h ?_)⟩
  · intro y
    simp [Heap.single_val]
  simp [Heap.supp_single, Val.supp_name]

omit [Infinite A] in
private theorem contradicts_privateFresh (b : A) :
    (Val.name b, Heap.single b (.num 1)) ∉ privateFresh A := by
  rintro ⟨a, he, hn⟩
  have eq : b = a := by simpa using congrArg Heap.dom he
  exact hn (congrArg Val.name eq)

/-- The §8.7 triple fails even though the post is invariant under
all renamings. The one-cell guard can return the allocated address. -/
theorem allocation_plain (x : A) :
    ¬ (heapThreads A).Triple (plain (allocateThenTake x)) {Heap.empty} (privateFresh A) := by
  intro tr
  let F := heapFamily (cellInv x)
  let k := fun _ : A => heapSection F (headRead x)
  have hc := supports_plain (supports_trackedSection F (supports_headRead x))
  rw [plain_section] at hc
  have hk : FunSupports (↑(supp F ∪ {x}) : Set A) k := fun π hp _ => hc π hp
  have ha := (plan_source (allocation_plan x x x false)).1
  rw [plain_allocateThenTake] at ha tr
  obtain ⟨_, hs⟩ := (sourceBlock_code (cellRegistry x x) [] [] (supports_one (A := A))).2
  have hb := (cut_iff ha hs hk supports_privateFresh).mp tr
  have hq := supports_needed hk (supports_privateFresh (A := A))
  have alloc := (heap_embed_iff supports_one hq).mp hb
  obtain ⟨b, hn⟩ := Finset.exists_notMem (supp F ∪ {x})
  have bx : b ≠ x := fun e => hn (by simp [e])
  let h := Heap.single b (.num 1)
  let j := Heap.single x (.name b)
  have ex : (heapMachine A).Exits (allocateOne A) Heap.empty {b} b h := by
    apply exits_op_iff.mpr
    refine ⟨_, SSA.step_alloc _ _, ⟨b, ?_, by simp [Val.supp_num], rfl⟩, ?_, ?_, ?_⟩
    · change b ∉ supp (emp : Heap A)
      simp [NomSepAlg.supp_emp]
    · erw [supp_prod]
      simp [h, Heap.supp_single]
    · erw [SSA.supp_alloc, Val.supp_num]
      simp
    change Disjoint {b} (supp (emp : Heap A))
    simp [NomSepAlg.supp_emp]
  obtain ⟨p, hj, htr⟩ := alloc.exits hq rfl (join_emp _) ex (by simpa [NomSepAlg.supp_emp] using hn)
  rw [join_func (join_emp _) hj] at htr
  have tail : (heapThreads A).Triple (heapSection F (headRead x)) {h} (privateFresh A) := htr
  have hg : j ∈ F.sat () := by intro y; simp [j, Heap.single_val]
  obtain ⟨l, hl⟩ := Finset.exists_notMem ({x, b} : Finset A)
  obtain ⟨τ, ht⟩ := Finset.exists_notMem ({l, x, b} : Finset A)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl ht
  have fit := (compatible_iff τ l h j).mpr (by
    simp [h, j, Heap.single_val, hl, ht, bx, Ne.symm hl.2, Finset.disjoint_left])
  have hd := heapFamily_determinate (cellInv x)
  obtain ⟨v, hv, post⟩ := (guarded_read_iff hd supports_privateFresh).mp
    ((guarded_read_all hd supports_privateFresh).mp tail l τ) h rfl j hg fit
  have eq : v = Val.name b := by
    simpa [h, j, Heap.union_val, Heap.single_val, Ne.symm bx] using hv.symm
  exact contradicts_privateFresh b (eq ▸ post)

end SSA.RALockTranslation.Proofs
