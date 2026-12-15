module

public import Silmaril.SSA.Krishnaswami.Std.Model.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_equivariant : (mach 𝔸).Equivariant := by
  rintro π ⟨k, arg⟩ w
  cases k with
  | read =>
    revert arg
    intro (l : 𝔸)
    show (mach 𝔸).step ⟨SEOp.read, π l⟩ (π • w) =
      ((mach 𝔸).step ⟨SEOp.read, l⟩ w).map fun O => (fun x => π • x) '' O
    rw [step_read, step_read, smul_val, FinPerm.inv_apply_self]
    cases w.val l with
    | none => rfl
    | some v =>
      show some ({Res.mk ∅ (π • v, π • w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) =
        some ((fun x => π • x) '' ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))))
      rw [Set.image_singleton]
      rfl
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := arg
    show (mach 𝔸).step ⟨SEOp.write, (π l, π • v)⟩ (π • w) =
      ((mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w).map fun O => (fun x => π • x) '' O
    rw [step_write, step_write]
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left (smul_mem_dom.2 hl), ite_eq_left hl]
      show some ({Res.mk ∅ (PUnit.unit, (π • w).set (π l) (π • v))} :
          Set (Res 𝔸 (PUnit × Heap 𝔸))) =
        some ((fun x => π • x) '' ({Res.mk ∅ (PUnit.unit, w.set l v)} :
          Set (Res 𝔸 (PUnit × Heap 𝔸))))
      rw [Set.image_singleton, ← smul_set]
      rfl
    · rw [ite_eq_right fun h => hl (smul_mem_dom.1 h), ite_eq_right hl]
      rfl
  | alloc =>
    revert arg
    intro (arg : Val 𝔸)
    exact heap_equivariant π ⟨HKind.alloc, arg⟩ w
  | free =>
    revert arg
    intro (l : 𝔸)
    show (mach 𝔸).step ⟨SEOp.free, π l⟩ (π • w) =
      ((mach 𝔸).step ⟨SEOp.free, l⟩ w).map fun O => (fun x => π • x) '' O
    rw [step_free, step_free]
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left (smul_mem_dom.2 hl), ite_eq_left hl]
      show some ({Res.mk ∅ (PUnit.unit, (π • w).erase (π l))} : Set (Res 𝔸 (PUnit × Heap 𝔸))) =
        some ((fun x => π • x) '' ({Res.mk ∅ (PUnit.unit, w.erase l)} :
          Set (Res 𝔸 (PUnit × Heap 𝔸))))
      rw [Set.image_singleton, ← smul_erase]
      rfl
    · rw [ite_eq_right fun h => hl (smul_mem_dom.1 h), ite_eq_right hl]
      rfl
  | ch =>
    revert arg
    intro (arg : PUnit)
    show (mach 𝔸).step ⟨SEOp.ch, arg⟩ (π • w) =
      ((mach 𝔸).step ⟨SEOp.ch, arg⟩ w).map fun O => (fun x => π • x) '' O
    rw [step_ch, step_ch]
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

theorem proof_noInvent : (mach 𝔸).NoInvent := by
  rintro ⟨k, arg⟩ w
  rw [ActSig.supp_act]
  cases k with
  | read =>
    revert arg
    intro (l : 𝔸) O hstep o ho
    change (mach 𝔸).step ⟨SEOp.read, l⟩ w = some O at hstep
    rw [step_read] at hstep
    cases e : w.val l with
    | none => rw [e] at hstep; cases hstep
    | some v =>
      rw [e] at hstep
      obtain rfl := Option.some.inj hstep
      obtain rfl := Set.mem_singleton_iff.1 ho
      show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅ ((v, w) : Val 𝔸 × Heap 𝔸)) ⊆ _ ∪ supp w
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod]
      exact Finset.union_subset ((supp_val_subset e).trans Finset.subset_union_right)
        Finset.subset_union_right
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := arg
    intro O hstep o ho
    change (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = some O at hstep
    rw [step_write] at hstep
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left hl] at hstep
      obtain rfl := Option.some.inj hstep
      obtain rfl := Set.mem_singleton_iff.1 ho
      show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅ ((PUnit.unit, w.set l v) : PUnit × Heap 𝔸)) ⊆
        supp ((l, v) : 𝔸 × Val 𝔸) ∪ supp w
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, supp_punit, Finset.empty_union, supp_prod,
        supp_name]
      intro a ha
      have := supp_set_subset w l v ha
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at this ⊢
      tauto
    · rw [ite_eq_right hl] at hstep
      cases hstep
  | alloc =>
    revert arg
    intro (v : Val 𝔸) O hstep o ho
    have := heap_noInvent ⟨HKind.alloc, v⟩ w O hstep o ho
    rw [ActSig.supp_act] at this
    exact this
  | free =>
    revert arg
    intro (l : 𝔸) O hstep o ho
    change (mach 𝔸).step ⟨SEOp.free, l⟩ w = some O at hstep
    rw [step_free] at hstep
    by_cases hl : l ∈ w.dom
    · rw [ite_eq_left hl] at hstep
      obtain rfl := Option.some.inj hstep
      obtain rfl := Set.mem_singleton_iff.1 ho
      show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅ ((PUnit.unit, w.erase l) : PUnit × Heap 𝔸)) ⊆ _ ∪ supp w
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, supp_punit, Finset.empty_union]
      exact (supp_erase_subset w l).trans Finset.subset_union_right
    · rw [ite_eq_right hl] at hstep
      cases hstep
  | ch =>
    revert arg
    intro (t : PUnit) O hstep o ho
    change (mach 𝔸).step ⟨SEOp.ch, t⟩ w = some O at hstep
    rw [step_ch] at hstep
    obtain rfl := Option.some.inj hstep
    rcases ho with rfl | rfl <;>
      show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅ ((_, w) : (PUnit ⊕ PUnit) × Heap 𝔸)) ⊆ _ ∪ supp w <;>
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, supp_choice, Finset.empty_union] <;>
      exact Finset.subset_union_right

theorem proof_w2 : NomSepAlg.W2 𝔸 (Heap 𝔸) := by
  rintro p w π C C' ⟨wp, hd, -⟩ hC' h1 _ h3
  refine ⟨union w (π • p), ?_, rfl⟩
  rw [Finset.disjoint_left] at hd ⊢
  intro b hbw hbp
  rw [smul_dom, FinPerm.mem_map] at hbp
  have hbC' : b ∉ C' := fun hb => Finset.disjoint_left.1 hC' hb
    (Finset.mem_union_right _ (dom_subset_supp w hbw))
  have haC' : π⁻¹ b ∉ C' := fun ha => Finset.disjoint_left.1 hC' ha
    (Finset.mem_union_left _ (dom_subset_supp p hbp))
  by_cases haC : π⁻¹ b ∈ C
  · have := h1 _ haC
    rw [FinPerm.apply_inv_self] at this
    exact hbC' this
  · have e := h3 _ haC haC'
    rw [FinPerm.apply_inv_self] at e
    rw [← e] at hbp
    exact hd hbw hbp

theorem proof_read_ne_none {l : 𝔸} {h : Heap 𝔸} (h0 : (mach 𝔸).step ⟨SEOp.read, l⟩ h ≠ none) :
    ∃ v, h.val l = some v :=
  SSA.read_ne_none h0

theorem proof_read_mem {l : 𝔸} {w w' : Heap 𝔸} {v b : Val 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))} (e : w.val l = some v)
    (hstep : (mach 𝔸).step ⟨SEOp.read, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = v ∧ w' = w :=
  SSA.read_mem e hstep hmem hsub

theorem proof_localAct_read (l : 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.read, l⟩ where
  safe := fun {h g w} h0 hj => by
    obtain ⟨v, e⟩ := proof_read_ne_none h0
    rw [step_read, join_val hj e]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ h0 hj hstep hmem hsub _ _ => by
    obtain ⟨v, e⟩ := proof_read_ne_none h0
    obtain ⟨-, -, rfl⟩ := proof_read_mem (join_val hj e) hstep hmem hsub
    exact ⟨h, hj⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨v, e⟩ := proof_read_ne_none h0
    obtain ⟨rfl, rfl, rfl⟩ := proof_read_mem (join_val hj e) hstep hmem hsub
    obtain rfl := join_cancel hj hj'
    refine ⟨w₂, _, hj₂, (step_read l w₂).trans (by rw [join_val hj₂ e]; rfl), ?_⟩
    exact Set.mem_singleton _

theorem proof_write_ne_none {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ h ≠ none) : l ∈ h.dom := by
  rw [step_write] at h0
  by_contra hl
  exact h0 (ite_eq_right hl)

theorem proof_write_mem {l : 𝔸} {w w' : Heap 𝔸} {v : Val 𝔸} {b : PUnit} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (PUnit × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ w' = w.set l v := by
  rw [step_write, ite_eq_left hl] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  obtain ⟨-, rfl⟩ := Prod.mk.inj e'
  exact ⟨rfl, rfl⟩

theorem proof_localAct_write (l : 𝔸) (v : Val 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.write, (l, v)⟩ where
  safe := fun {h g w} h0 hj => by
    rw [step_write, ite_eq_left (mem_dom_left hj (proof_write_ne_none h0))]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ h0 hj hstep hmem hsub _ _ => by
    have hl := proof_write_ne_none h0
    obtain ⟨-, rfl⟩ := proof_write_mem (mem_dom_left hj hl) hstep hmem hsub
    exact ⟨h.set l v, join_set hj (not_mem_right hj hl) v⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    have hl := proof_write_ne_none h0
    obtain ⟨rfl, rfl⟩ := proof_write_mem (mem_dom_left hj hl) hstep hmem hsub
    obtain rfl := join_cancel hj' (join_set hj (not_mem_right hj hl) v)
    refine ⟨w₂.set l v, _, join_set hj₂ (not_mem_right hj₂ hl) v,
      (step_write l v w₂).trans (ite_eq_left (mem_dom_left hj₂ hl)), ?_⟩
    exact Set.mem_singleton _

theorem proof_alloc_mem {w w' : Heap 𝔸} {v : Val 𝔸} {b : 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (hstep : (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) (hdv : Disjoint B (supp v)) (hdw : Disjoint B (supp w)) :
    B = {b} ∧ b ∉ supp w ∧ b ∉ supp v ∧ w' = w.set b v :=
  SSA.alloc_mem hstep hmem hsub hdv hdw

theorem proof_supp_alloc (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (⟨SEOp.alloc, v⟩ : (asig 𝔸).Act) = supp v :=
  ActSig.supp_act _

theorem proof_localAct_alloc (v : Val 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.alloc, v⟩ where
  safe := fun _ _ => by
    rw [step_alloc]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ _ hj hstep hmem hsub hda hdw => by
    rw [proof_supp_alloc] at hda
    obtain ⟨-, hb, -, rfl⟩ := proof_alloc_mem hstep hmem hsub hda hdw
    refine ⟨h.set _ v, join_set hj (fun hin => hb (dom_subset_supp w ?_)) v⟩
    rw [join_dom hj]
    exact Finset.mem_union_right _ hin
  move := fun {h g w} _ B (b : 𝔸) _ h' g₂ w₂ _ hj hstep hmem hsub hda hdw hj' hj₂ hd => by
    rw [proof_supp_alloc] at hda
    obtain ⟨rfl, hb, hbv, rfl⟩ := proof_alloc_mem hstep hmem hsub hda hdw
    rw [Heap.w1 _ _ _ hj] at hb
    have hbh : b ∉ supp h := fun hin => hb (Finset.mem_union_left _ hin)
    have hbg : b ∉ g.dom := fun hin => hb (Finset.mem_union_right _ (dom_subset_supp g hin))
    have hbg₂ : b ∉ supp g₂ := fun hin =>
      Finset.disjoint_left.1 hd (Finset.mem_singleton_self b) hin
    obtain rfl := join_cancel hj' (join_set hj hbg v)
    refine ⟨w₂.set b v, _, join_set hj₂ (fun hin => hbg₂ (dom_subset_supp g₂ hin)) v,
      step_alloc v w₂, b, ?_, hbv, rfl⟩
    rw [Heap.w1 _ _ _ hj₂]
    exact fun hin => (Finset.mem_union.1 hin).elim hbh hbg₂

theorem proof_free_ne_none {l : 𝔸} {h : Heap 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOp.free, l⟩ h ≠ none) : l ∈ h.dom := by
  rw [step_free] at h0
  by_contra hl
  exact h0 (ite_eq_right hl)

theorem proof_free_mem {l : 𝔸} {w w' : Heap 𝔸} {b : PUnit} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (PUnit × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (mach 𝔸).step ⟨SEOp.free, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ w' = w.erase l := by
  rw [step_free, ite_eq_left hl] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  obtain ⟨-, rfl⟩ := Prod.mk.inj e'
  exact ⟨rfl, rfl⟩

theorem proof_localAct_free (l : 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.free, l⟩ where
  safe := fun {h g w} h0 hj => by
    rw [step_free, ite_eq_left (mem_dom_left hj (proof_free_ne_none h0))]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ h0 hj hstep hmem hsub _ _ => by
    have hl := proof_free_ne_none h0
    obtain ⟨-, rfl⟩ := proof_free_mem (mem_dom_left hj hl) hstep hmem hsub
    exact ⟨h.erase l, join_erase hj hl⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    have hl := proof_free_ne_none h0
    obtain ⟨rfl, rfl⟩ := proof_free_mem (mem_dom_left hj hl) hstep hmem hsub
    obtain rfl := join_cancel hj' (join_erase hj hl)
    refine ⟨w₂.erase l, _, join_erase hj₂ hl,
      (step_free l w₂).trans (ite_eq_left (mem_dom_left hj₂ hl)), ?_⟩
    exact Set.mem_singleton _

theorem proof_localAct : ∀ a : (asig 𝔸).Act, (mach 𝔸).LocalAct a := by
  rintro ⟨k, arg⟩
  cases k with
  | read => exact proof_localAct_read (𝔸 := 𝔸) arg
  | write => exact proof_localAct_write (𝔸 := 𝔸) (Prod.fst arg) (Prod.snd arg)
  | alloc => exact proof_localAct_alloc (𝔸 := 𝔸) arg
  | free => exact proof_localAct_free (𝔸 := 𝔸) arg
  | ch => exact (sched (𝔸 := 𝔸)).localAct

end Std

end SSA
