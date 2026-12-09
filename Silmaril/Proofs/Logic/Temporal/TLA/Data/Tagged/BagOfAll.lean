module

public import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Bags

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.BagOfAllProofs

open Graph BagProofs

universe u

variable {F G : Value.{u} → Value.{u}} {g h : Graph.{u}} {d e : Value.{u}}

open Classical in
theorem count_fiberCopies (hd : g.domain.mem d) :
    (g.fiberCopies F e).count d = if F d = e then g.count d else 0 := by
  have hl : (g.fiberCopies F e).lookup d = some (if F d = e then g.copies d else .integer 0) :=
    lookup_ofFn hd
  by_cases hF : F d = e
  · simp only [count, copies, hl, hF, ite_true, Option.getD_some]
  · simp [count, copies, hl, hF]

theorem copies_fiberCopies_of_bag (hg : g.IsBag) (hd : g.domain.mem d) :
    (g.fiberCopies F e).copies d = .integer ((g.fiberCopies F e).count d) := by
  classical
  have hl : (g.fiberCopies F e).lookup d = some (if F d = e then g.copies d else .integer 0) :=
    lookup_ofFn hd
  rw [count_fiberCopies hd]
  by_cases hF : F d = e
  · rw [copies, hl, Option.getD_some]
    simp only [hF, ite_true]
    exact copies_of_bag hg d
  · simp [copies, hl, hF]

/-- The support of a count lies in the domain. -/
theorem support_count_subset (g : Graph.{u}) : Function.support g.count ⊆ g.domain.elements :=
  fun _ hx => by_contra fun m => hx (count_of_not_mem m)

/-- Sums of counts over sets that agree on the domain are equal. -/
theorem finsum_count_congr {s t : Set Value.{u}} (h : s ∩ g.domain.elements = t ∩ g.domain.elements) :
    ∑ᶠ x ∈ s, g.count x = ∑ᶠ x ∈ t, g.count x := by
  refine finsum_mem_inter_support_eq _ _ _ ?_
  have := support_count_subset g
  rw [← Set.inter_eq_right.mpr this, ← Set.inter_assoc, ← Set.inter_assoc, h]

theorem partialCount_fiberCopies (F : Value.{u} → Value.{u}) (g : Graph.{u}) (e : Value.{u}) :
    (g.fiberCopies F e).partialCount g.domain = ∑ᶠ d ∈ F ⁻¹' {e}, g.count d := by
  classical
  rw [partialCount, finsum_mem_def, finsum_mem_def]
  congr 1
  funext x
  by_cases hx : g.domain.mem x
  · have hx' : x ∈ g.domain.elements := hx
    rw [Set.indicator_of_mem hx', count_fiberCopies hx]
    by_cases hF : F x = e
    · simp only [hF, ite_true, Set.indicator_of_mem (show x ∈ F ⁻¹' {e} from hF)]
    · simp only [hF, ite_false, Set.indicator_of_notMem (show x ∉ F ⁻¹' {e} from hF)]
  · have hx' : x ∉ g.domain.elements := hx
    rw [Set.indicator_of_notMem hx']
    by_cases hF : x ∈ F ⁻¹' {e}
    · rw [Set.indicator_of_mem hF, count_of_not_mem hx]
    · rw [Set.indicator_of_notMem hF]

theorem count_bagOfAll (F : Value.{u} → Value.{u}) (g : Graph.{u}) (e : Value.{u}) :
    (g.bagOfAll F).count e = ∑ᶠ d ∈ F ⁻¹' {e}, g.count d := by
  by_cases he : (g.domain.image F).mem e
  · have hl : (g.bagOfAll F).lookup e =
        some (.integer ((g.fiberCopies F e).partialCount g.domain)) := lookup_ofFn he
    rw [count, copies, hl, Option.getD_some, Value.asInt_integer, Option.getD_some,
      partialCount_fiberCopies]
    simp
  · rw [count_of_not_mem (by simpa [bagOfAll] using he)]
    refine (finsum_mem_eq_zero_of_forall_eq_zero fun d hd => count_of_not_mem fun m => he ?_).symm
    exact SetData.mem_image.mpr ⟨d, m, hd⟩

theorem elements_image (F : Value.{u} → Value.{u}) (s : SetData.{u}) :
    (s.image F).elements = F '' s.elements := by
  ext x
  exact SetData.mem_image

theorem finite_image (F : Value.{u} → Value.{u}) {s : SetData.{u}} (hs : s.Finite) :
    (s.image F).Finite := by
  rw [SetData.Finite, elements_image]
  exact Set.Finite.image F hs

theorem isBag_bagOfAll (hg : g.IsBag)
    (hF : ∀ e, (F ⁻¹' {e} ∩ g.domain.elements).Finite) : (g.bagOfAll F).IsBag := by
  intro e y hr
  obtain ⟨he, rfl⟩ := relates_ofFn.mp hr
  obtain ⟨d, hd, rfl⟩ := SetData.mem_image.mp he
  refine ⟨(g.fiberCopies F (F d)).partialCount g.domain, ?_, rfl⟩
  rw [partialCount_fiberCopies,
    finsum_count_congr (t := F ⁻¹' {F d} ∩ g.domain.elements) (by rw [Set.inter_assoc, Set.inter_self])]
  have hm : d ∈ F ⁻¹' {F d} ∩ g.domain.elements := ⟨rfl, hd⟩
  have fresh : d ∉ (F ⁻¹' {F d} ∩ g.domain.elements) \ {d} := fun m => m.2 (Set.mem_singleton d)
  rw [← Set.insert_eq_of_mem hm, ← Set.insert_sdiff_singleton,
    finsum_mem_insert (fun d => g.count d) fresh ((hF (F d)).sdiff)]
  exact Nat.add_pos_left (count_pos hg hd) _

theorem domain_bagOfAll (F : Value.{u} → Value.{u}) (g : Graph.{u}) :
    (g.bagOfAll F).domain = g.domain.image F :=
  domain_ofFn _ _

theorem isBag_bagOfAll_of_finite (hg : g.IsBag) (hfin : g.domain.Finite) : (g.bagOfAll F).IsBag :=
  isBag_bagOfAll hg fun _ => Set.Finite.subset hfin Set.inter_subset_right

/-- The fibers of `F` over a set `S` regroup the counts over its preimage. -/
theorem finsum_fibers (hfin : g.domain.Finite) (S : Set Value.{u}) :
    ∑ᶠ e ∈ S, ∑ᶠ d ∈ F ⁻¹' {e}, g.count d = ∑ᶠ d ∈ F ⁻¹' S, g.count d := by
  have inner : ∀ e, ∑ᶠ d ∈ F ⁻¹' {e}, g.count d = ∑ᶠ d ∈ F ⁻¹' {e} ∩ g.domain.elements, g.count d :=
    fun e => finsum_count_congr (by rw [Set.inter_assoc, Set.inter_self])
  have outer : ∑ᶠ e ∈ S, ∑ᶠ d ∈ F ⁻¹' {e}, g.count d =
      ∑ᶠ e ∈ S ∩ F '' g.domain.elements, ∑ᶠ d ∈ F ⁻¹' {e} ∩ g.domain.elements, g.count d := by
    simp only [inner]
    refine (finsum_mem_inter_support_eq _ _ _ ?_)
    ext e
    constructor
    · rintro ⟨hs, hne⟩
      refine ⟨⟨hs, ?_⟩, hne⟩
      by_contra hn
      exact hne (finsum_mem_eq_zero_of_forall_eq_zero fun d hd => absurd ⟨d, hd.2, hd.1⟩ hn)
    · rintro ⟨⟨hs, -⟩, hne⟩
      exact ⟨hs, hne⟩
  rw [outer, ← finsum_mem_biUnion]
  · refine finsum_count_congr ?_
    ext d
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_image, exists_prop]
    constructor
    · rintro ⟨⟨e, ⟨hs, -⟩, rfl, hd⟩, -⟩
      exact ⟨hs, hd⟩
    · rintro ⟨hs, hd⟩
      exact ⟨⟨F d, ⟨hs, d, hd, rfl⟩, rfl, hd⟩, hd⟩
  · intro a _ b _ hab
    refine Set.disjoint_left.mpr fun d ha hb => hab ?_
    exact ha.1.symm.trans hb.1
  · exact (Set.Finite.image F hfin).subset Set.inter_subset_right
  · exact fun _ _ => hfin.subset Set.inter_subset_right

theorem bagCardinality_bagOfAll (hg : g.IsBag) (hfin : g.domain.Finite) :
    (g.bagOfAll F).bagCardinality = g.bagCardinality := by
  have fin : (g.bagOfAll F).domain.Finite := by
    rw [domain_bagOfAll]
    exact finite_image F hfin
  rw [bagCardinality_of_bag (isBag_bagOfAll_of_finite hg hfin) fin, bagCardinality_of_bag hg hfin]
  congr 1
  rw [partialCount, partialCount, domain_bagOfAll, elements_image]
  simp only [count_bagOfAll]
  rw [finsum_fibers hfin]
  refine finsum_count_congr ?_
  ext d
  exact ⟨fun h => ⟨h.2, h.2⟩, fun h => ⟨⟨d, h.2, rfl⟩, h.2⟩⟩

theorem bagOfAll_comp (hg : g.IsBag) (hfin : g.domain.Finite) :
    (g.bagOfAll F).bagOfAll G = g.bagOfAll (G ∘ F) := by
  have hF := isBag_bagOfAll_of_finite (F := F) hg hfin
  refine bag_ext (isBag_bagOfAll_of_finite hF (by rw [domain_bagOfAll]; exact finite_image F hfin))
    (isBag_bagOfAll_of_finite hg hfin) fun v => ?_
  rw [count_bagOfAll, count_bagOfAll]
  simp only [count_bagOfAll]
  rw [finsum_fibers hfin]
  rfl

theorem count_bagOfAll_of_injOn (hinj : Set.InjOn F g.domain.elements) (hd : g.domain.mem d) :
    (g.bagOfAll F).count (F d) = g.count d := by
  rw [count_bagOfAll, finsum_count_congr (t := {d})]
  · exact finsum_mem_singleton
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, m⟩
      exact ⟨hinj m hd hx, m⟩
    · rintro ⟨rfl, m⟩
      exact ⟨rfl, m⟩

theorem bagOfAll_id (hg : g.IsBag) : g.bagOfAll id = g := by
  refine bag_ext (isBag_bagOfAll hg fun e => (Set.finite_singleton e).subset Set.inter_subset_left) hg
    fun e => ?_
  rw [count_bagOfAll]
  exact finsum_mem_singleton

theorem bagOfAll_bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag)
    (fg : g.domain.Finite) (fh : h.domain.Finite) :
    (bagSum numeric g h).bagOfAll F = bagSum numeric (g.bagOfAll F) (h.bagOfAll F) := by
  have hs := isBag_bagSum numeric hg hh
  have fs : (bagSum numeric g h).domain.Finite := by
    rw [show (bagSum numeric g h).domain = g.domain.union h.domain from domain_ofFn _ _]
    exact SetData.Finite.union fg fh
  refine bag_ext (isBag_bagOfAll_of_finite hs fs)
    (isBag_bagSum numeric (isBag_bagOfAll_of_finite hg fg) (isBag_bagOfAll_of_finite hh fh)) fun e => ?_
  rw [count_bagSum numeric (isBag_bagOfAll_of_finite hg fg) (isBag_bagOfAll_of_finite hh fh),
    count_bagOfAll, count_bagOfAll, count_bagOfAll]
  simp only [count_bagSum numeric hg hh]
  exact finsum_mem_add_distrib' ((fg.subset (support_count_subset g)).subset Set.inter_subset_right)
    ((fh.subset (support_count_subset h)).subset Set.inter_subset_right)

theorem bagOfAll_emptyBag (F : Value.{u} → Value.{u}) :
    (setToBag SetData.empty).bagOfAll F = setToBag SetData.empty := by
  have fin : (setToBag SetData.empty.{u}).domain.Finite := by
    rw [show (setToBag SetData.empty.{u}).domain = SetData.empty from domain_ofFn _ _]
    exact SetData.finite_enum []
  have absent : ∀ x : Value.{u}, ¬ SetData.empty.mem x :=
    fun x => by simp [SetData.empty, SetData.mem, ZFSet.notMem_empty]
  refine bag_ext (isBag_bagOfAll_of_finite (isBag_setToBag _) fin) (isBag_setToBag _) fun e => ?_
  rw [count_bagOfAll, count_setToBag, ite_eq_right_of_eq_false _ _ (eq_false (absent e))]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun d _ => by rw [count_setToBag, ite_eq_right_of_eq_false _ _ (eq_false (absent d))]

theorem partialCount_enum (g : Graph.{u}) {xs : List Value.{u}} (hxs : xs.Nodup) :
    g.partialCount (SetData.enum xs) = (xs.map g.count).sum := by
  classical
  have he : (SetData.enum xs).elements = ↑xs.toFinset := by
    ext x
    simp [SetData.elements]
  rw [partialCount, he, finsum_mem_coe_finset, List.sum_toFinset _ hxs]

open Classical in
/-- On a domain listed without repetition, a count of `BagOfAll` is a list sum
over the keys with that value. -/
theorem count_bagOfAll_enum {xs : List Value.{u}} (hxs : xs.Nodup) (hd : g.domain = SetData.enum xs)
    (F : Value.{u} → Value.{u}) (e : Value.{u}) :
    (g.bagOfAll F).count e = ((xs.filter fun d => F d = e).map g.count).sum := by
  rw [count_bagOfAll, finsum_count_congr (t := ↑(xs.filter fun d => F d = e).toFinset), finsum_mem_coe_finset,
    List.sum_toFinset _ (hxs.filter _)]
  ext x
  simp only [hd, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter,
    List.toFinset_filter, List.mem_toFinset, decide_eq_true_eq]
  simp [SetData.elements, and_comm]

open Classical in
theorem bagOfAll_reference (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (hg : g.IsBag) (hfin : g.domain.Finite) (he : (g.domain.image F).mem e) :
    ∃ dsum : SetData.{u} → Value.{u}, (g.bagOfAll F).lookup e = some (dsum g.domain) ∧
      ∀ t, t.subset g.domain → dsum t = if t = SetData.empty then .integer 0 else
        Value.add numeric ((g.fiberCopies F e).copies (choice.choose t.mem))
          (dsum (t.diff (SetData.enum [choice.choose t.mem]))) :=
  ⟨fun t => .integer ((g.fiberCopies F e).partialCount t), lookup_ofFn (f := fun e =>
    .integer ((g.fiberCopies F e).partialCount g.domain)) he, fun _ ht =>
    partialCount_value_reference numeric choice _ (hfin.subset fun x m => ht x m)
      fun x m => copies_fiberCopies_of_bag hg (ht x m)⟩

open Classical in
theorem bagOfAll_reference_unique (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (hg : g.IsBag) (hfin : g.domain.Finite) (he : (g.domain.image F).mem e) (dsum : SetData.{u} → Value.{u})
    (hd : ∀ t, t.subset g.domain → dsum t = if t = SetData.empty then .integer 0 else
      Value.add numeric ((g.fiberCopies F e).copies (choice.choose t.mem))
        (dsum (t.diff (SetData.enum [choice.choose t.mem])))) :
    (g.bagOfAll F).lookup e = some (dsum g.domain) := by
  have hl : (g.bagOfAll F).lookup e = some (.integer ((g.fiberCopies F e).partialCount g.domain)) :=
    lookup_ofFn he
  rw [hl, partialCount_value_unique numeric choice _ hfin
    (fun x m => copies_fiberCopies_of_bag hg m) dsum hd]

end Silmaril.Logic.Temporal.TLA.Data.Tagged.BagOfAllProofs
