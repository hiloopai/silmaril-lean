module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Specs.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Heap

open scoped Pointwise

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_readSpec_valid : (readSpec (𝔸 := 𝔸)).Valid False := by
  intro (l : 𝔸) (v : Val 𝔸) h hh g w hj
  obtain rfl : h = Heap.single l v := hh
  have e : w.val l = some v := join_val hj (single_val_self l v)
  refine ⟨{Res.mk ∅ (v, w)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = _
    rw [step_readD16, e]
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
  have hl : l ∈ (Heap.single l v').dom := mem_dom_single l v'
  refine ⟨{Res.mk ∅ (PUnit.unit, w.set l v)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = _
    rw [step_writeD16, ite_eq_left (mem_dom_left hj hl)]
    rfl
  · intro o ho
    refine ⟨∅, PUnit.unit, Heap.single l v, w.set l v, ho, Finset.disjoint_empty_left _, ?_,
      rfl, ?_, False.elim⟩
    · have := join_set hj (not_mem_right hj hl) v
      rwa [set_single] at this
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
  refine ⟨_, step_allocD16 v w, ?_, ?_⟩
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
  have hl : l ∈ (Heap.single l v).dom := mem_dom_single l v
  refine ⟨{Res.mk ∅ (PUnit.unit, w.erase l)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w = _
    rw [step_freeD16, ite_eq_left (mem_dom_left hj hl)]
    rfl
  · intro o ho
    refine ⟨∅, PUnit.unit, emp, w.erase l, ho, Finset.disjoint_empty_left _, ?_, rfl, ?_,
      False.elim⟩
    · have := join_erase hj hl
      rwa [erase_single] at this
    · rw [supp_prod, supp_punit, NomSepAlg.supp_emp, Finset.union_empty]
      exact Finset.empty_subset _

theorem proof_flipSpec_valid : (flipSpec (𝔸 := 𝔸)).Valid False := by
  intro (t : PUnit) b h hh g w hj
  obtain rfl : h = emp := hh
  refine ⟨_, step_flip t w, ?_, ?_⟩
  · exact Set.nonempty_iff_ne_empty.1 ⟨_, Or.inl rfl⟩
  · have hs : ∀ x : PUnit ⊕ PUnit, supp (𝔸 := 𝔸) ((x, emp) : (PUnit ⊕ PUnit) × Heap 𝔸) ⊆
        supp (𝔸 := 𝔸) t ∪ supp (𝔸 := 𝔸) b ∪ supp (𝔸 := 𝔸) (emp : Heap 𝔸) ∪ ∅ := fun x => by
      rw [supp_prod, supp_choice, NomSepAlg.supp_emp, Finset.union_empty]
      exact Finset.empty_subset _
    rintro o (rfl | rfl)
    · exact ⟨∅, _, emp, w, rfl, Finset.disjoint_empty_left _, hj, rfl, hs _, False.elim⟩
    · exact ⟨∅, _, emp, w, rfl, Finset.disjoint_empty_left _, hj, rfl, hs _, False.elim⟩

theorem proof_valid_imp {f : SEOpD16} {sp : Ref.Spec (model 𝔸).toInterpretation f} {fr fr' : Prop}
    (h : sp.Valid fr)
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
  | flip => exact proof_valid_imp proof_flipSpec_valid fun e => by cases e

theorem proof_readOnly_read : (model 𝔸).ReadOnly SEOpD16.read := by
  intro (l : 𝔸) w O hstep
  change (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some O at hstep
  rw [step_readD16] at hstep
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

theorem proof_deterministic_read : (model 𝔸).Deterministic SEOpD16.read := fun a w O hstep => by
  obtain ⟨b, rfl⟩ := proof_readOnly_read a w O hstep
  exact det_of_singleton rfl

theorem proof_deterministic_write : (model 𝔸).Deterministic SEOpD16.write := by
  rintro ⟨l, v⟩ w O hstep
  change (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = some O at hstep
  rw [step_writeD16] at hstep
  by_cases hl : l ∈ w.dom
  · rw [ite_eq_left hl] at hstep
    exact det_of_singleton (Option.some.inj hstep).symm
  · rw [ite_eq_right hl] at hstep
    cases hstep

theorem proof_deterministic_free : (model 𝔸).Deterministic SEOpD16.free := by
  intro (l : 𝔸) w O hstep
  change (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w = some O at hstep
  rw [step_freeD16] at hstep
  by_cases hl : l ∈ w.dom
  · rw [ite_eq_left hl] at hstep
    exact det_of_singleton (Option.some.inj hstep).symm
  · rw [ite_eq_right hl] at hstep
    cases hstep

theorem proof_deterministic_alloc : (model 𝔸).Deterministic SEOpD16.alloc := by
  intro (v : Val 𝔸) w O hstep
  change (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w = some O at hstep
  rw [step_allocD16] at hstep
  obtain rfl := Option.some.inj hstep
  rintro o ⟨l, hlw, hlv, rfl⟩ o' ⟨l', hlw', hlv', rfl⟩
  exact alloc_outcome_eq v w hlw hlv hlw' hlv'

theorem proof_not_readOnly_alloc : ¬ (model 𝔸).ReadOnly SEOpD16.alloc := by
  intro H
  obtain ⟨b, hb⟩ := H (Val.num 0) (emp : Heap 𝔸) _ (step_allocD16 (Val.num 0) emp)
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) (emp : Heap 𝔸))
  have hmem : (Res.mk {l} (l, (emp : Heap 𝔸).set l (Val.num 0)) : Res 𝔸 (𝔸 × Heap 𝔸)) ∈
      ({Res.mk ∅ (b, emp)} : Set (Res 𝔸 (𝔸 × Heap 𝔸))) :=
    (Set.ext_iff.1 hb _).1 ⟨l, hl, by rw [Val.supp_num]; exact Finset.notMem_empty l, rfl⟩
  have hsub : ({l} : Finset 𝔸) ⊆ supp (𝔸 := 𝔸) ((l, (emp : Heap 𝔸).set l (Val.num 0)) : 𝔸 × Heap 𝔸) := by
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨-, h0⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  exact Finset.singleton_ne_empty l h0

theorem proof_not_deterministic_flip : ¬ (model 𝔸).Deterministic SEOpD16.flip := by
  intro H
  have h := H PUnit.unit (emp : Heap 𝔸) _ (step_flip PUnit.unit emp) _ (Or.inl rfl) _ (Or.inr rfl)
  obtain ⟨e, -⟩ := Res.eq_of_mk_eq_mk_empty h
  cases (Prod.mk.inj e).1

end SC.Std

end SSA.Designated
