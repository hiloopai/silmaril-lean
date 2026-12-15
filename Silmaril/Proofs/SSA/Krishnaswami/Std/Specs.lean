module

public import Silmaril.SSA.Krishnaswami.Std.Specs.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Specs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem proof_set_single (l : 𝔸) (v v' : Val 𝔸) : (Heap.single l v').set l v = Heap.single l v := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.set_val, Heap.single_val, Heap.single_val]
  by_cases e : a = l
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]

omit [Infinite 𝔸] in
theorem proof_erase_single (l : 𝔸) (v : Val 𝔸) : (Heap.single l v).erase l = (emp : Heap 𝔸) :=
  Heap.erase_set (h := Heap.empty) (Finset.notMem_empty l) v

omit [Infinite 𝔸] in
theorem proof_mem_dom_single (l : 𝔸) (v : Val 𝔸) : l ∈ (Heap.single l v).dom :=
  Finset.mem_singleton_self l

omit [Infinite 𝔸] in
theorem proof_single_inj {l l' : 𝔸} {v v' : Val 𝔸} (e : Heap.single l v = Heap.single l' v') :
    l = l' ∧ v = v' := by
  have hl : l = l' := by
    have : l ∈ (Heap.single l' v').dom := e ▸ proof_mem_dom_single l v
    exact Finset.mem_singleton.1 this
  subst hl
  have := congrFun (congrArg Heap.val e) l
  rw [single_val_self, single_val_self] at this
  exact ⟨rfl, Option.some.inj this⟩

theorem proof_readSpec_valid : (readSpec (𝔸 := 𝔸)).Valid False := by
  intro (l : 𝔸) (v : Val 𝔸) h hh g w hj
  obtain rfl : h = Heap.single l v := hh
  have e : w.val l = some v := join_val hj (single_val_self l v)
  refine ⟨{Res.mk ∅ (v, w)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show (mach 𝔸).step ⟨SEOp.read, l⟩ w = _
    rw [step_read, e]
    rfl
  · intro o ho
    refine ⟨∅, v, Heap.single l v, w, ho, Finset.disjoint_empty_left _, hj, ⟨rfl, rfl⟩, ?_,
      False.elim⟩
    rw [supp_prod]
    exact Finset.union_subset
      ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)

theorem proof_writeSpec_valid : (writeSpec (𝔸 := 𝔸)).Valid False := by
  rintro ⟨l, v⟩ b h ⟨v', rfl⟩ g w hj
  have hl : l ∈ (Heap.single l v').dom := proof_mem_dom_single l v'
  refine ⟨{Res.mk ∅ (PUnit.unit, w.set l v)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = _
    rw [step_write, ite_eq_left (mem_dom_left hj hl)]
    rfl
  · intro o ho
    refine ⟨∅, PUnit.unit, Heap.single l v, w.set l v, ho, Finset.disjoint_empty_left _, ?_,
      rfl, ?_, False.elim⟩
    · have := join_set hj (not_mem_right hj hl) v
      rwa [proof_set_single] at this
    · rw [supp_prod]
      refine Finset.union_subset ?_ ?_
      · rw [supp_punit]
        exact Finset.empty_subset _
      · refine (Finset.Subset.trans ?_ Finset.subset_union_left).trans
          (Finset.subset_union_left.trans Finset.subset_union_left)
        show supp (𝔸 := 𝔸) (Heap.single l v) ⊆ supp (𝔸 := 𝔸) ((l, v) : 𝔸 × Val 𝔸)
        rw [supp_single, supp_prod, supp_name]
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at ha ⊢
        exact ha

theorem proof_allocSpec_valid : (allocSpec (𝔸 := 𝔸)).Valid True := by
  intro (v : Val 𝔸) b h hh g w hj
  obtain rfl : h = emp := hh
  obtain rfl : w = g := join_func hj (join_comm (join_emp g))
  refine ⟨_, step_alloc v w, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w ∪ supp (𝔸 := 𝔸) v)
    rw [Finset.mem_union, not_or] at hl
    exact Set.nonempty_iff_ne_empty.1 ⟨_, l, hl.1, hl.2, rfl⟩
  · rintro o ⟨l, hlw, hlv, rfl⟩
    have hld : l ∉ w.dom := fun hin => hlw (dom_subset_supp w hin)
    refine ⟨{l}, l, Heap.single l v, w.set l v, rfl, ?_, join_comm (join_single hld v), rfl, ?_,
      fun _ => ?_⟩
    · rw [Finset.disjoint_singleton_left]
      intro hin
      rw [NomSepAlg.supp_emp, Finset.union_empty] at hin
      rcases Finset.mem_union.1 hin with hin | hin
      · rcases Finset.mem_union.1 hin with hin | hin
        · exact hlv hin
        · exact Finset.notMem_empty l ((Finset.ext_iff.1 (supp_punit (𝔸 := 𝔸) b) l).1 hin)
      · exact hlw hin
    · show supp (𝔸 := 𝔸) ((l, Heap.single l v) : 𝔸 × Heap 𝔸) ⊆ _
      rw [supp_prod, supp_single, supp_name]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at ha ⊢
      tauto
    · show supp (𝔸 := 𝔸) l ⊆ {l}
      rw [supp_name]

theorem proof_freeSpec_valid : (freeSpec (𝔸 := 𝔸)).Valid False := by
  rintro (l : 𝔸) b h ⟨v, rfl⟩ g w hj
  have hl : l ∈ (Heap.single l v).dom := proof_mem_dom_single l v
  refine ⟨{Res.mk ∅ (PUnit.unit, w.erase l)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show (mach 𝔸).step ⟨SEOp.free, l⟩ w = _
    rw [step_free, ite_eq_left (mem_dom_left hj hl)]
    rfl
  · intro o ho
    refine ⟨∅, PUnit.unit, emp, w.erase l, ho, Finset.disjoint_empty_left _, ?_, rfl, ?_,
      False.elim⟩
    · have := join_erase hj hl
      rwa [proof_erase_single] at this
    · rw [supp_prod, supp_punit, NomSepAlg.supp_emp, Finset.union_empty]
      exact Finset.empty_subset _

theorem proof_chSpec_valid : (chSpec (𝔸 := 𝔸)).Valid False := by
  intro (t : PUnit) b h hh g w hj
  obtain rfl : h = emp := hh
  refine ⟨_, step_ch t w, ?_, ?_⟩
  · exact Set.nonempty_iff_ne_empty.1 ⟨_, Or.inl rfl⟩
  · have hs : ∀ x : PUnit ⊕ PUnit, supp (𝔸 := 𝔸) ((x, emp) : (PUnit ⊕ PUnit) × Heap 𝔸) ⊆
        supp (𝔸 := 𝔸) t ∪ supp (𝔸 := 𝔸) b ∪ supp (𝔸 := 𝔸) (emp : Heap 𝔸) ∪ ∅ := fun x => by
      rw [supp_prod, supp_choice, NomSepAlg.supp_emp, Finset.union_empty]
      exact Finset.empty_subset _
    rintro o (rfl | rfl)
    · exact ⟨∅, _, emp, w, rfl, Finset.disjoint_empty_left _, hj, rfl, hs _, False.elim⟩
    · exact ⟨∅, _, emp, w, rfl, Finset.disjoint_empty_left _, hj, rfl, hs _, False.elim⟩

theorem proof_valid_imp {f : SEOp} {sp : Ref.Spec (model 𝔸) f} {fr fr' : Prop} (h : sp.Valid fr)
    (hfr : fr' → fr) : sp.Valid fr' := fun a b h₀ hh g w hj => by
  obtain ⟨O, h1, h2, h3⟩ := h a b h₀ hh g w hj
  refine ⟨O, h1, h2, fun o ho => ?_⟩
  obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
  exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun e => e6 (hfr e)⟩

theorem proof_specs_valid : ∀ f, ((specs 𝔸).sp f).Valid ((specs 𝔸).fresh f) := by
  intro f
  cases f with
  | read => exact proof_valid_imp proof_readSpec_valid fun e => by cases e
  | write => exact proof_valid_imp proof_writeSpec_valid fun e => by cases e
  | alloc => exact proof_valid_imp proof_allocSpec_valid fun _ => trivial
  | free => exact proof_valid_imp proof_freeSpec_valid fun e => by cases e
  | ch => exact proof_valid_imp proof_chSpec_valid fun e => by cases e

theorem proof_readOnly_read : (model 𝔸).ReadOnly SEOp.read := by
  intro (l : 𝔸) w O hstep
  change (mach 𝔸).step ⟨SEOp.read, l⟩ w = some O at hstep
  rw [step_read] at hstep
  cases e : w.val l with
  | none => rw [e] at hstep; cases hstep
  | some v =>
    rw [e] at hstep
    exact ⟨v, (Option.some.inj hstep).symm⟩

/-- An action whose step is one outcome is deterministic. -/
private theorem det_of_singleton {X : Type} [Nominal 𝔸 X] {O : Set (Res 𝔸 X)} {o₀ : Res 𝔸 X}
    (h : O = {o₀}) : ∀ o ∈ O, ∀ o' ∈ O, o = o' := by
  subst h
  rintro o rfl o' rfl
  rfl

theorem proof_deterministic_read : (model 𝔸).Deterministic SEOp.read := by
  intro a w O hstep
  obtain ⟨b, rfl⟩ := proof_readOnly_read a w O hstep
  exact det_of_singleton rfl

theorem proof_deterministic_write : (model 𝔸).Deterministic SEOp.write := by
  rintro ⟨l, v⟩ w O hstep
  change (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = some O at hstep
  rw [step_write] at hstep
  by_cases hl : l ∈ w.dom
  · rw [ite_eq_left hl] at hstep
    exact det_of_singleton (Option.some.inj hstep).symm
  · rw [ite_eq_right hl] at hstep
    cases hstep

theorem proof_deterministic_free : (model 𝔸).Deterministic SEOp.free := by
  intro (l : 𝔸) w O hstep
  change (mach 𝔸).step ⟨SEOp.free, l⟩ w = some O at hstep
  rw [step_free] at hstep
  by_cases hl : l ∈ w.dom
  · rw [ite_eq_left hl] at hstep
    exact det_of_singleton (Option.some.inj hstep).symm
  · rw [ite_eq_right hl] at hstep
    cases hstep

theorem proof_alloc_outcome_eq (v : Val 𝔸) (w : Heap 𝔸) {l l' : 𝔸} (hlw : l ∉ supp (𝔸 := 𝔸) w)
    (hlv : l ∉ supp (𝔸 := 𝔸) v) (hlw' : l' ∉ supp (𝔸 := 𝔸) w) (hlv' : l' ∉ supp (𝔸 := 𝔸) v) :
    (Res.mk {l} (l, w.set l v) : Res 𝔸 (𝔸 × Heap 𝔸)) = Res.mk {l'} (l', w.set l' v) := by
  have hw : FinPerm.swap l l' • w = w := smul_eq_of_fixes_supp fun a ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hlw (e ▸ ha)) (fun e => hlw' (e ▸ ha))
  have hv : FinPerm.swap l l' • v = v := smul_eq_of_fixes_supp fun a ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hlv (e ▸ ha)) (fun e => hlv' (e ▸ ha))
  have hfix : FinPerm.swap l l' • (Res.mk {l} (l, w.set l v) : Res 𝔸 (𝔸 × Heap 𝔸)) =
      Res.mk {l} (l, w.set l v) := by
    refine smul_eq_of_fixes_supp fun a ha => ?_
    rw [Res.supp_mk, Finset.mem_sdiff, supp_prod, supp_name, Finset.mem_singleton] at ha
    have ha' : a ∈ supp (𝔸 := 𝔸) (w.set l v) := (Finset.mem_union.1 ha.1).resolve_left fun h => ha.2 (Finset.mem_singleton.1 h)
    have h3 := supp_set_subset w l v ha'
    rw [Finset.mem_insert, Finset.mem_union] at h3
    have h4 : a ∈ supp (𝔸 := 𝔸) w ∨ a ∈ supp (𝔸 := 𝔸) v := h3.resolve_left ha.2
    refine FinPerm.swap_apply_of_ne_of_ne ha.2 fun e => ?_
    subst e
    exact h4.elim hlw' hlv'
  rw [← hfix, Res.smul_mk, Finset.map_singleton]
  show Res.mk {FinPerm.swap l l' l} (FinPerm.swap l l' l, FinPerm.swap l l' • w.set l v) = _
  rw [smul_set, hw, hv, FinPerm.swap_apply_left]

theorem proof_deterministic_alloc : (model 𝔸).Deterministic SEOp.alloc := by
  intro (v : Val 𝔸) w O hstep
  change (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = some O at hstep
  rw [step_alloc] at hstep
  obtain rfl := Option.some.inj hstep
  rintro o ⟨l, hlw, hlv, rfl⟩ o' ⟨l', hlw', hlv', rfl⟩
  exact proof_alloc_outcome_eq v w hlw hlv hlw' hlv'

theorem proof_not_readOnly_alloc : ¬ (model 𝔸).ReadOnly SEOp.alloc := by
  intro H
  obtain ⟨b, hb⟩ := H (Val.num 0) (emp : Heap 𝔸) _ (step_alloc (Val.num 0) emp)
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) (emp : Heap 𝔸))
  have hmem : (Res.mk {l} (l, (emp : Heap 𝔸).set l (Val.num 0)) : Res 𝔸 (𝔸 × Heap 𝔸)) ∈
      ({Res.mk ∅ (b, emp)} : Set (Res 𝔸 (𝔸 × Heap 𝔸))) :=
    (Set.ext_iff.1 hb _).1 ⟨l, hl, by rw [Val.supp_num]; exact Finset.notMem_empty l, rfl⟩
  have hsub : ({l} : Finset 𝔸) ⊆ supp (𝔸 := 𝔸) ((l, (emp : Heap 𝔸).set l (Val.num 0)) : 𝔸 × Heap 𝔸) := by
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨-, h0⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  exact Finset.singleton_ne_empty l h0

theorem proof_not_deterministic_ch : ¬ (model 𝔸).Deterministic SEOp.ch := by
  intro H
  have h := H PUnit.unit (emp : Heap 𝔸) _ (step_ch PUnit.unit emp) _ (Or.inl rfl) _ (Or.inr rfl)
  obtain ⟨e, -⟩ := Res.eq_of_mk_eq_mk_empty h
  cases (Prod.mk.inj e).1

end Std

end SSA
