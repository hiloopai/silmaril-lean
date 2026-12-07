module

public import Mathlib.Algebra.BigOperators.Finprod
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Bags.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Thms
import Mathlib.Data.Finset.Max
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Bags

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.SubBagProofs

open Graph

universe u

variable {g h f : Graph.{u}} {x y v : Value.{u}} {t : SetData.{u}}

/-! ### `RemoveFromDom` and the extension in `Combine` -/

theorem copies_ofFn {s : SetData.{u}} {F : Value.{u} → Value.{u}} (hx : s.mem x) :
    (ofFn s F).copies x = F x := by
  simp [copies, lookup_ofFn hx]

theorem count_eq_of_copies {n : Int} (hc : g.copies x = .integer n) : g.count x = n.toNat := by
  simp [count, hc, Value.asInt_integer]

open Classical in
theorem copies_removeFromDom (x y : Value.{u}) (f : Graph.{u}) :
    (removeFromDom x f).copies y = if y = x then .integer 0 else f.copies y := by
  by_cases hy : (f.domain.diff (SetData.enum [x])).mem y
  · have hne : y ≠ x := fun e => (SetData.mem_diff.mp hy).2 (by simp [e])
    rw [removeFromDom, copies_ofFn hy, ite_eq_right hne]
  · rw [BagProofs.copies_of_not_mem (by simpa [removeFromDom] using hy)]
    by_cases hyx : y = x
    · rw [ite_eq_left hyx]
    · rw [ite_eq_right hyx, BagProofs.copies_of_not_mem]
      intro m
      exact hy (SetData.mem_diff.mpr ⟨m, by simpa using hyx⟩)

open Classical in
theorem count_removeFromDom (x y : Value.{u}) (f : Graph.{u}) :
    (removeFromDom x f).count y = if y = x then 0 else f.count y := by
  by_cases hyx : y = x
  · rw [ite_eq_left hyx, count_eq_of_copies (by rw [copies_removeFromDom, ite_eq_left hyx])]
    rfl
  · rw [ite_eq_right hyx]
    simp [count, copies_removeFromDom, hyx]

theorem domain_removeFromDom (x : Value.{u}) (f : Graph.{u}) :
    (removeFromDom x f).domain = f.domain.diff (SetData.enum [x]) := by
  simp [removeFromDom]

theorem isBag_removeFromDom (hf : f.IsBag) (x : Value.{u}) : (removeFromDom x f).IsBag := by
  intro k y hr
  obtain ⟨hk, rfl⟩ := relates_ofFn.mp hr
  have hk' := (SetData.mem_diff.mp hk).1
  exact ⟨f.count k, BagProofs.count_pos hf hk', BagProofs.copies_of_bag hf k⟩

open Classical in
theorem copies_extendAt (x i y : Value.{u}) (f : Graph.{u}) :
    (extendAt x i f).copies y = if y = x then i else f.copies y := by
  by_cases hyx : y = x
  · rw [extendAt, copies_ofFn (SetData.mem_union.mpr (Or.inr (by simp [hyx])))]
  · by_cases hy : f.domain.mem y
    · rw [extendAt, copies_ofFn (SetData.mem_union.mpr (Or.inl hy))]
    · rw [ite_eq_right hyx, BagProofs.copies_of_not_mem hy, BagProofs.copies_of_not_mem]
      simp [extendAt, hy, hyx]

open Classical in
theorem count_extendAt (x y : Value.{u}) (i : Int) (f : Graph.{u}) :
    (extendAt x (.integer i) f).count y = if y = x then i.toNat else f.count y := by
  by_cases hyx : y = x
  · rw [ite_eq_left hyx, count_eq_of_copies (by rw [copies_extendAt, ite_eq_left hyx])]
  · rw [ite_eq_right hyx]
    simp [count, copies_extendAt, hyx]

theorem domain_extendAt (x i : Value.{u}) (f : Graph.{u}) :
    (extendAt x i f).domain = f.domain.union (SetData.enum [x]) := by
  simp [extendAt]

theorem isBag_extendAt (hf : f.IsBag) {i : Int} (hi : 1 ≤ i) (x : Value.{u}) :
    (extendAt x (.integer i) f).IsBag := by
  intro k y hr
  obtain ⟨hk, rfl⟩ := relates_ofFn.mp hr
  by_cases hkx : k = x
  · refine ⟨i.toNat, by omega, ?_⟩
    simp only [hkx, ite_true]
    congr 1
    omega
  · rw [ite_eq_right hkx]
    have hk' : f.domain.mem k := by
      rcases SetData.mem_union.mp hk with m | m
      · exact m
      · exact absurd (by simpa using m) hkx
    exact ⟨f.count k, BagProofs.count_pos hf hk', BagProofs.copies_of_bag hf k⟩

/-- A key of a bag is restored by extending its removal with its own count. -/
theorem extendAt_removeFromDom (hf : f.IsBag) (hx : f.domain.mem x) :
    extendAt x (.integer (f.count x)) (removeFromDom x f) = f := by
  have pos := BagProofs.count_pos hf hx
  refine BagProofs.bag_ext (isBag_extendAt (isBag_removeFromDom hf x) (by omega) x) hf fun y => ?_
  rw [count_extendAt, count_removeFromDom]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp [hyx]

/-- Removing an added key gives back the bag it was added to. -/
theorem removeFromDom_extendAt (hx : ¬ f.domain.mem x) (i : Value.{u}) :
    removeFromDom x (extendAt x i f) = f := by
  refine ext_of_domain_lookup ?_ fun y hy => ?_
  · apply SetData.ext
    intro y
    rw [domain_removeFromDom, domain_extendAt, SetData.mem_diff, SetData.mem_union]
    by_cases hyx : y = x
    · subst hyx
      simp [hx]
    · simp [hyx]
  · have hne : y ≠ x := fun e => (SetData.mem_diff.mp (by rwa [domain_removeFromDom] at hy)).2 (by simp [e])
    have hyf : f.domain.mem y := by
      have := (SetData.mem_diff.mp (by rwa [domain_removeFromDom] at hy)).1
      rw [domain_extendAt] at this
      rcases SetData.mem_union.mp this with m | m
      · exact m
      · exact absurd (by simpa using m) hne
    rw [removeFromDom, lookup_ofFn (by rwa [domain_removeFromDom] at hy)]
    obtain ⟨z, hz⟩ := mem_domain.mp hyf
    rw [lookup_eq_some.mpr hz, copies_extendAt, ite_eq_right hne, BagProofs.copies_of_relates hz]

theorem mem_domain_extendAt_self (x i : Value.{u}) (f : Graph.{u}) : (extendAt x i f).domain.mem x := by
  rw [domain_extendAt]
  exact SetData.mem_union.mpr (Or.inr (by simp))

/-! ### The empty bag and `<< >>` -/

theorem empty_domain_eq (hg : g.domain = SetData.empty) (hh : h.domain = SetData.empty) : g = h :=
  ext_of_domain_lookup (hg.trans hh.symm) fun x hx => by
    rw [hg] at hx
    exact absurd hx (ZFSet.notMem_empty _)

theorem domain_tuple_nil : (Graph.tuple ([] : List Value.{u})).domain = SetData.empty := by
  apply SetData.ext
  intro x
  rw [domain_tuple, SetData.mem_intRange]
  simp only [List.length_nil, Nat.cast_zero]
  exact ⟨fun ⟨_, _, h1, h2⟩ => absurd (lt_of_lt_of_le (by omega : (0 : Int) < 1) (h1.trans h2)) (lt_irrefl 0),
    fun m => absurd m (ZFSet.notMem_empty _)⟩

theorem domain_setToBag_empty : (setToBag SetData.empty.{u}).domain = SetData.empty := by
  simp [setToBag]

theorem tuple_nil_eq_emptyBag : Value.tuple ([] : List Value.{u}) = .function (setToBag SetData.empty) :=
  congrArg Value.function (empty_domain_eq domain_tuple_nil domain_setToBag_empty)

/-- `BB = << >>` exactly when `BB` has no keys. -/
theorem function_eq_tuple_nil : Value.function g = Value.tuple [] ↔ g.domain = SetData.empty := by
  rw [tuple_nil_eq_emptyBag]
  exact ⟨fun e => Value.function_injective e ▸ domain_setToBag_empty,
    fun e => congrArg Value.function (empty_domain_eq e domain_setToBag_empty)⟩

/-! ### Membership -/

theorem mem_subBagsOn : (g.subBagsOn t).mem v ↔
    ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ h.domain.subset t ∧ ∀ x, h.count x ≤ g.count x := by
  rw [subBagsOn, SetData.mem_sep]
  refine ⟨fun m => m.2, fun m => ⟨?_, m⟩⟩
  obtain ⟨h, rfl, hb, hd, -⟩ := m
  refine SetData.mem_sUnion.mpr ⟨h.domain.functionSet .naturals, SetData.mem_image.mpr
    ⟨.set h.domain, SetData.mem_powerset_set.mpr hd, by simp⟩, SetData.mem_functionSet.mpr
      ⟨h, rfl, rfl, fun x y r => ?_⟩⟩
  obtain ⟨n, -, rfl⟩ := hb x y r
  exact (SetData.integer_mem_naturals _).mpr (by omega)

theorem mem_subBags : g.subBags.mem v ↔
    ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ ∀ x, h.count x ≤ g.count x := by
  rw [subBags, mem_subBagsOn]
  refine ⟨fun ⟨h, e, hb, _, hc⟩ => ⟨h, e, hb, hc⟩, fun ⟨h, e, hb, hc⟩ => ⟨h, e, hb, fun x hx => ?_, hc⟩⟩
  by_contra hg
  have := hc x
  rw [BagProofs.count_of_not_mem hg] at this
  have := BagProofs.count_pos hb hx
  omega

theorem mem_subBags_iff_subbag (numeric : Unspecified.{u}) (hg : g.IsBag) : g.subBags.mem v ↔
    ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ Subbag numeric h g := by
  rw [mem_subBags]
  exact exists_congr fun h => ⟨fun ⟨e, hb, hc⟩ => ⟨e, hb, (BagProofs.subbag_iff numeric hb hg).mpr hc⟩,
    fun ⟨e, hb, hs⟩ => ⟨e, hb, (BagProofs.subbag_iff numeric hb hg).mp hs⟩⟩

theorem subBagsOn_empty : g.subBagsOn SetData.empty = SetData.enum [Value.tuple []] := by
  apply SetData.ext
  intro v
  rw [mem_subBagsOn, SetData.mem_enum, List.mem_singleton, tuple_nil_eq_emptyBag]
  constructor
  · rintro ⟨h, rfl, -, hd, -⟩
    refine congrArg Value.function (empty_domain_eq ?_ domain_setToBag_empty)
    exact SetData.ext fun x => ⟨fun m => hd x m, fun m => absurd m (ZFSet.notMem_empty _)⟩
  · rintro rfl
    refine ⟨_, rfl, BagProofs.isBag_setToBag _, fun x m => by rwa [domain_setToBag_empty] at m, fun x => ?_⟩
    rw [BagProofs.count_of_not_mem (by rw [domain_setToBag_empty]; exact ZFSet.notMem_empty _)]
    exact Nat.zero_le _

theorem mem_combine {s : SetData.{u}} : (g.combine x s).mem v ↔ s.mem v ∨
    ∃ f : Graph.{u}, s.mem (.function f) ∧ ∃ i : Int, 1 ≤ i ∧ i ≤ g.count x ∧
      v = .function (extendAt x (.integer i) f) := by
  rw [combine, SetData.mem_union, SetData.mem_sUnion]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨T, hT, hv⟩
    obtain ⟨w, hw, he⟩ := SetData.mem_image.mp hT
    obtain ⟨hws, hsome⟩ := SetData.mem_sep.mp hw
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
    have hwf : w = .function f := (Value.asFunction_eq_some.mp hf).symm
    rw [← Value.set_injective he] at hv
    obtain ⟨k, hk, rfl⟩ := SetData.mem_image.mp hv
    obtain ⟨i, rfl, lo, hi⟩ := (SetData.mem_intRange _ _).mp hk
    exact ⟨f, hwf ▸ hws, i, lo, hi, by rw [hf]; rfl⟩
  · rintro ⟨f, hf, i, lo, hi, rfl⟩
    refine ⟨_, SetData.mem_image.mpr ⟨.function f, SetData.mem_sep.mpr ⟨hf, by simp⟩, rfl⟩, ?_⟩
    exact SetData.mem_image.mpr ⟨.integer i, (SetData.integer_mem_intRange _ _ _).mpr ⟨lo, hi⟩, by simp⟩

/-- The `Combine` step: the subbags with keys in `t` are those without `x`, and
each of those extended by `1..g.count x` copies of `x`. No hypothesis on `g`. -/
theorem subBagsOn_remove (hx : t.mem x) :
    g.subBagsOn t = g.combine x (g.subBagsOn (t.diff (SetData.enum [x]))) := by
  apply SetData.ext
  intro v
  rw [mem_combine, mem_subBagsOn, mem_subBagsOn]
  constructor
  · rintro ⟨h, rfl, hb, hd, hc⟩
    by_cases hxh : h.domain.mem x
    · refine Or.inr ⟨removeFromDom x h, mem_subBagsOn.mpr ⟨_, rfl, isBag_removeFromDom hb x, ?_, ?_⟩,
        h.count x, by have := BagProofs.count_pos hb hxh; omega, by have := hc x; omega, ?_⟩
      · intro y hy
        rw [domain_removeFromDom, SetData.mem_diff] at hy
        exact SetData.mem_diff.mpr ⟨hd y hy.1, hy.2⟩
      · intro y
        rw [count_removeFromDom]
        split
        · exact Nat.zero_le _
        · exact hc y
      · rw [extendAt_removeFromDom hb hxh]
    · refine Or.inl ⟨h, rfl, hb, fun y hy => SetData.mem_diff.mpr ⟨hd y hy, ?_⟩, hc⟩
      intro m
      rw [SetData.mem_enum, List.mem_singleton] at m
      exact hxh (m ▸ hy)
  · rintro (⟨h, rfl, hb, hd, hc⟩ | ⟨f, hf, i, lo, hi, rfl⟩)
    · exact ⟨h, rfl, hb, fun y hy => (SetData.mem_diff.mp (hd y hy)).1, hc⟩
    · obtain ⟨f', e, hb, hd, hc⟩ := mem_subBagsOn.mp hf
      cases Value.function_injective e
      refine ⟨_, rfl, isBag_extendAt hb lo x, fun y hy => ?_, fun y => ?_⟩
      · rw [domain_extendAt] at hy
        rcases SetData.mem_union.mp hy with m | m
        · exact (SetData.mem_diff.mp (hd y m)).1
        · rw [SetData.mem_enum, List.mem_singleton] at m
          exact m ▸ hx
      · rw [count_extendAt]
        split
        · next e => subst e; omega
        · exact hc y

/-! ### The pinned `RSB` recursion -/

open Classical in
/-- `subBagsOn g (DOMAIN BB)` solves the `RSB` equation at every graph, for any
choice policy. -/
theorem subBagsOn_solves (choice : Data.ChoicePolicy Value.{u}) (bb : Graph.{u}) :
    g.subBagsOn bb.domain = if Value.function bb = Value.tuple [] then SetData.enum [Value.tuple []]
      else g.combine (choice.choose bb.domain.mem)
        (g.subBagsOn (removeFromDom (choice.choose bb.domain.mem) bb).domain) := by
  split
  · next e => rw [function_eq_tuple_nil.mp e, subBagsOn_empty]
  · next e =>
    have : ∃ x, bb.domain.mem x := by
      by_contra none
      push Not at none
      exact e (function_eq_tuple_nil.mpr (SetData.ext fun x =>
        ⟨fun m => absurd m (none x), fun m => absurd m (ZFSet.notMem_empty _)⟩))
    rw [domain_removeFromDom]
    exact subBagsOn_remove (choice.witness this)

theorem solves_reference (choice : Data.ChoicePolicy Value.{u}) (biggest : Int) :
    g.SolvesSubBagRecursion choice biggest fun bb => g.subBagsOn bb.domain :=
  fun bb _ => subBagsOn_solves choice bb

theorem mem_rsbDomain {biggest : Int} : (g.rsbDomain biggest).mem (.function h) ↔
    h.domain.subset g.domain ∧ ∀ x y, h.relates x y → ∃ k : Int, y = .integer k ∧ 1 ≤ k ∧ k ≤ biggest := by
  rw [rsbDomain, SetData.mem_sUnion]
  constructor
  · rintro ⟨T, hT, hv⟩
    obtain ⟨w, hw, he⟩ := SetData.mem_image.mp hT
    obtain ⟨S, rfl, hS⟩ := SetData.mem_powerset.mp hw
    rw [← Value.set_injective he, Value.asSet_set, Option.getD_some] at hv
    obtain ⟨h', e, hd, hr⟩ := SetData.mem_functionSet.mp hv
    cases Value.function_injective e
    refine ⟨hd ▸ hS, fun x y r => ?_⟩
    obtain ⟨k, rfl, lo, hi⟩ := (SetData.mem_intRange _ _).mp (hr x y r)
    exact ⟨k, rfl, lo, hi⟩
  · rintro ⟨hd, hr⟩
    refine ⟨h.domain.functionSet (SetData.intRange 1 biggest), SetData.mem_image.mpr
      ⟨.set h.domain, SetData.mem_powerset_set.mpr hd, by simp⟩, SetData.mem_functionSet.mpr
        ⟨h, rfl, rfl, fun x y r => ?_⟩⟩
    obtain ⟨k, rfl, lo, hi⟩ := hr x y r
    exact (SetData.integer_mem_intRange _ _ _).mpr ⟨lo, hi⟩

theorem mem_rsbDomain_self (hg : g.IsBag) {biggest : Int} (hbig : ∀ x, (g.count x : Int) ≤ biggest) :
    (g.rsbDomain biggest).mem (.function g) := by
  refine mem_rsbDomain.mpr ⟨fun _ m => m, fun x y r => ?_⟩
  obtain ⟨n, pos, rfl⟩ := hg x y r
  have := hbig x
  rw [count_eq_of_copies (BagProofs.copies_of_relates r)] at this
  exact ⟨n, rfl, by omega, by simpa using this⟩

/-- A key with a zero multiplicity puts `B` outside the domain of `RSB`, so
`RSB[B]` is an application outside the function's domain. -/
theorem not_mem_rsbDomain_of_zero (hx : g.relates x (.integer 0)) {biggest : Int} :
    ¬ (g.rsbDomain biggest).mem (.function g) := by
  intro m
  obtain ⟨k, e, lo, -⟩ := (mem_rsbDomain.mp m).2 x _ hx
  have := Value.integer_injective e
  omega

theorem removeFromDom_mem_rsbDomain {biggest : Int} (hb : (g.rsbDomain biggest).mem (.function h)) (x : Value.{u}) :
    (g.rsbDomain biggest).mem (.function (removeFromDom x h)) := by
  obtain ⟨hd, hr⟩ := mem_rsbDomain.mp hb
  refine mem_rsbDomain.mpr ⟨fun y m => hd y (by rw [domain_removeFromDom] at m; exact (SetData.mem_diff.mp m).1),
    fun y z r => ?_⟩
  obtain ⟨hy, rfl⟩ := relates_ofFn.mp r
  obtain ⟨w, hw⟩ := mem_domain.mp (SetData.mem_diff.mp hy).1
  rw [BagProofs.copies_of_relates hw]
  exact hr y w hw

private theorem elements_remove (s : SetData.{u}) (c : Value.{u}) :
    (s.diff (SetData.enum [c])).elements = s.elements \ {c} := by
  ext x
  simp [SetData.elements]

open Classical in
/-- On a finite domain every solution agrees with `subBagsOn` at each `BB` in
the domain of `RSB`, whatever the choice policy. -/
theorem solves_unique (choice : Data.ChoicePolicy Value.{u}) {biggest : Int} (hfin : g.domain.Finite)
    {rsb : Graph.{u} → SetData.{u}} (hrsb : g.SolvesSubBagRecursion choice biggest rsb)
    {bb : Graph.{u}} (hbb : (g.rsbDomain biggest).mem (.function bb)) :
    rsb bb = g.subBagsOn bb.domain := by
  suffices ∀ n (bb : Graph.{u}), (g.rsbDomain biggest).mem (.function bb) →
      bb.domain.elements.ncard = n → rsb bb = g.subBagsOn bb.domain from this _ bb hbb rfl
  intro n
  induction n with
  | zero =>
    intro bb hbb card
    have fb : bb.domain.Finite := hfin.subset (mem_rsbDomain.mp hbb).1
    have empty : bb.domain = SetData.empty := SetData.ext fun x =>
      ⟨fun m => absurd (show x ∈ bb.domain.elements from m) (((Set.ncard_eq_zero fb).mp card) ▸
        Set.notMem_empty x), fun m => absurd m (ZFSet.notMem_empty _)⟩
    rw [hrsb bb hbb, ite_eq_left (function_eq_tuple_nil.mpr empty), empty, subBagsOn_empty]
  | succ n ih =>
    intro bb hbb card
    have fb : bb.domain.Finite := hfin.subset (mem_rsbDomain.mp hbb).1
    by_cases e : Value.function bb = Value.tuple []
    · rw [hrsb bb hbb, ite_eq_left e, function_eq_tuple_nil.mp e, subBagsOn_empty]
    · rw [hrsb bb hbb, ite_eq_right e, subBagsOn_solves choice bb, ite_eq_right e]
      have : ∃ x, bb.domain.mem x := by
        by_contra none
        push Not at none
        exact e (function_eq_tuple_nil.mpr (SetData.ext fun x =>
          ⟨fun m => absurd m (none x), fun m => absurd m (ZFSet.notMem_empty _)⟩))
      have hc := choice.witness this
      rw [ih _ (removeFromDom_mem_rsbDomain hbb _)]
      rw [domain_removeFromDom, elements_remove, Set.ncard_sdiff_singleton_of_mem (s := bb.domain.elements) hc, card]
      rfl

/-! ### Infinite domains -/

/-- The subbags with a finite domain. -/
noncomputable def finiteSubBagsOn (g : Graph.{u}) (t : SetData.{u}) : SetData.{u} :=
  (g.subBagsOn t).sep fun v => ∃ h : Graph.{u}, v = .function h ∧ h.domain.Finite

theorem mem_finiteSubBagsOn : (finiteSubBagsOn g t).mem v ↔
    (g.subBagsOn t).mem v ∧ ∃ h : Graph.{u}, v = .function h ∧ h.domain.Finite := by
  rw [finiteSubBagsOn, SetData.mem_sep]

theorem finiteSubBagsOn_empty : finiteSubBagsOn g SetData.empty = SetData.enum [Value.tuple []] := by
  apply SetData.ext
  intro v
  rw [mem_finiteSubBagsOn, subBagsOn_empty]
  refine ⟨fun m => m.1, fun m => ⟨m, ?_⟩⟩
  rw [SetData.mem_enum, List.mem_singleton, tuple_nil_eq_emptyBag] at m
  exact ⟨_, m, by rw [domain_setToBag_empty]; exact SetData.finite_enum []⟩

theorem finiteSubBagsOn_remove (hx : t.mem x) :
    finiteSubBagsOn g t = g.combine x (finiteSubBagsOn g (t.diff (SetData.enum [x]))) := by
  apply SetData.ext
  intro v
  rw [mem_finiteSubBagsOn, subBagsOn_remove hx, mem_combine, mem_combine]
  simp only [mem_finiteSubBagsOn]
  constructor
  · rintro ⟨m | ⟨f, hf, i, lo, hi, rfl⟩, h, e, fin⟩
    · exact Or.inl ⟨m, h, e, fin⟩
    · cases Value.function_injective e
      refine Or.inr ⟨f, ⟨hf, f, rfl, ?_⟩, i, lo, hi, rfl⟩
      refine SetData.Finite.of_subset fin fun y m => ?_
      rw [domain_extendAt]
      exact SetData.mem_union.mpr (Or.inl m)
  · rintro (⟨m, fin⟩ | ⟨f, ⟨hf, f', e, fin⟩, i, lo, hi, rfl⟩)
    · exact ⟨Or.inl m, fin⟩
    · cases Value.function_injective e
      refine ⟨Or.inr ⟨f, hf, i, lo, hi, rfl⟩, _, rfl, ?_⟩
      rw [domain_extendAt]
      exact fin.union (SetData.finite_enum _)

open Classical in
theorem finiteSubBagsOn_solves (choice : Data.ChoicePolicy Value.{u}) (biggest : Int) :
    g.SolvesSubBagRecursion choice biggest fun bb => finiteSubBagsOn g bb.domain := by
  intro bb _
  dsimp only
  split
  · next e => rw [function_eq_tuple_nil.mp e, finiteSubBagsOn_empty]
  · next e =>
    have : ∃ x, bb.domain.mem x := by
      by_contra none
      push Not at none
      exact e (function_eq_tuple_nil.mpr (SetData.ext fun x =>
        ⟨fun m => absurd m (none x), fun m => absurd m (ZFSet.notMem_empty _)⟩))
    rw [domain_removeFromDom]
    exact finiteSubBagsOn_remove (choice.witness this)

theorem self_mem_subBags (hg : g.IsBag) : g.subBags.mem (.function g) :=
  mem_subBags.mpr ⟨g, rfl, hg, fun _ => le_refl _⟩

theorem emptyBag_mem_subBags (g : Graph.{u}) : g.subBags.mem (.function (setToBag SetData.empty)) := by
  refine mem_subBags.mpr ⟨_, rfl, BagProofs.isBag_setToBag _, fun x => ?_⟩
  rw [BagProofs.count_of_not_mem (by rw [domain_setToBag_empty]; exact ZFSet.notMem_empty _)]
  exact Nat.zero_le _

theorem solves_not_unique (choice : Data.ChoicePolicy Value.{u}) (biggest : Int) (hg : g.IsBag)
    (hinf : ¬ g.domain.Finite) :
    ∃ rsb : Graph.{u} → SetData.{u}, g.SolvesSubBagRecursion choice biggest rsb ∧ rsb g ≠ g.subBags := by
  refine ⟨fun bb => finiteSubBagsOn g bb.domain, finiteSubBagsOn_solves choice biggest, fun e => ?_⟩
  have m := self_mem_subBags hg
  rw [← e] at m
  obtain ⟨-, h, e', fin⟩ := mem_finiteSubBagsOn.mp m
  cases Value.function_injective e'
  exact hinf fin

/-! ### `Biggest` -/

theorem biggest_of_bag (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u}) (hg : g.IsBag)
    (hfin : g.domain.Finite) :
    ∃ n : Nat, g.biggest numeric choice = .integer n ∧ (∀ x, g.count x ≤ n) ∧
      (n = 0 ∨ ∃ x, g.domain.mem x ∧ g.count x = n) := by
  classical
  have range_mem : ∀ r, (g.domain.image g.copies).mem r ↔ ∃ x, g.domain.mem x ∧ r = .integer (g.count x) := by
    intro r
    rw [SetData.mem_image]
    exact exists_congr fun x => and_congr Iff.rfl (by rw [BagProofs.copies_of_bag hg x, eq_comm])
  by_cases empty : g.domain.image g.copies = SetData.empty
  · refine ⟨0, by rw [biggest, ite_eq_left empty]; rfl, fun x => ?_, Or.inl rfl⟩
    rw [BagProofs.count_of_not_mem]
    intro m
    have : (g.domain.image g.copies).mem (g.copies x) := SetData.mem_image.mpr ⟨x, m, rfl⟩
    rw [empty] at this
    exact ZFSet.notMem_empty _ this
  · have ne : ∃ x, g.domain.mem x := by
      by_contra none
      push Not at none
      exact empty (SetData.ext fun r => ⟨fun m => absurd (SetData.mem_image.mp m) (by
        rintro ⟨x, hx, -⟩; exact none x hx), fun m => absurd m (ZFSet.notMem_empty _)⟩)
    obtain ⟨x0, hx0⟩ := ne
    obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image hfin.toFinset g.count ⟨x0, hfin.mem_toFinset.mpr hx0⟩
    replace hxm : g.domain.mem xm := hfin.mem_toFinset.mp hxm
    replace hmax : ∀ y, g.domain.mem y → g.count y ≤ g.count xm := fun y hy => hmax y (hfin.mem_toFinset.mpr hy)
    have spec : ∃ r, (g.domain.image g.copies).mem r ∧
        ∀ s, (g.domain.image g.copies).mem s → (Value.le numeric s r).isTrue := by
      refine ⟨.integer (g.count xm), (range_mem _).mpr ⟨xm, hxm, rfl⟩, fun s hs => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (range_mem s).mp hs
      rw [Value.le_integer, Value.isTrue_ofProp]
      exact_mod_cast hmax y hy
    obtain ⟨hr, hle⟩ := choice.witness spec
    obtain ⟨y, hy, hry⟩ := (range_mem _).mp hr
    refine ⟨g.count y, by rw [biggest, ite_eq_right empty, hry], fun x => ?_, Or.inr ⟨y, hy, rfl⟩⟩
    by_cases hx : g.domain.mem x
    · have := hle _ ((range_mem _).mpr ⟨x, hx, rfl⟩)
      rw [hry, Value.le_integer, Value.isTrue_ofProp] at this
      exact_mod_cast this
    · rw [BagProofs.count_of_not_mem hx]
      exact Nat.zero_le _

theorem biggest_eq (numeric numeric' : Unspecified.{u}) (choice choice' : Data.ChoicePolicy Value.{u})
    (hg : g.IsBag) (hfin : g.domain.Finite) : g.biggest numeric choice = g.biggest numeric' choice' := by
  obtain ⟨n, hn, le, att⟩ := biggest_of_bag numeric choice hg hfin
  obtain ⟨m, hm, le', att'⟩ := biggest_of_bag numeric' choice' hg hfin
  rw [hn, hm]
  have h1 : n ≤ m := by
    rcases att with rfl | ⟨x, -, rfl⟩
    · exact Nat.zero_le _
    · exact le' x
  have h2 : m ≤ n := by
    rcases att' with rfl | ⟨x, -, rfl⟩
    · exact Nat.zero_le _
    · exact le x
  rw [Nat.le_antisymm h1 h2]

/-! ### Enumeration and cardinality -/

theorem mem_subBagList (xs : List Value.{u}) :
    h ∈ g.subBagList xs ↔ h.IsBag ∧ h.domain.subset (SetData.enum xs) ∧ ∀ y, h.count y ≤ g.count y := by
  induction xs generalizing h with
  | nil =>
    rw [subBagList, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨BagProofs.isBag_setToBag _, fun x m => by rwa [domain_setToBag_empty] at m, fun y => ?_⟩
      rw [BagProofs.count_of_not_mem (by rw [domain_setToBag_empty]; exact ZFSet.notMem_empty _)]
      exact Nat.zero_le _
    · rintro ⟨-, hd, -⟩
      exact empty_domain_eq (SetData.ext fun x => ⟨fun m => hd x m, fun m => absurd m (ZFSet.notMem_empty _)⟩)
        domain_setToBag_empty
  | cons x xs ih =>
    simp only [subBagList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro (m | ⟨f, hf, i, hi, rfl⟩)
      · obtain ⟨hb, hd, hc⟩ := ih.mp m
        exact ⟨hb, fun y m => by have := hd y m; simp_all, hc⟩
      · obtain ⟨hb, hd, hc⟩ := ih.mp hf
        refine ⟨isBag_extendAt hb (by omega) x, fun y m => ?_, fun y => ?_⟩
        · rw [domain_extendAt] at m
          rcases SetData.mem_union.mp m with m | m
          · have := hd y m; simp_all
          · simp_all
        · rw [count_extendAt]
          split
          · next e => subst e; omega
          · exact hc y
    · rintro ⟨hb, hd, hc⟩
      by_cases hxh : h.domain.mem x
      · refine Or.inr ⟨removeFromDom x h, ih.mpr ⟨isBag_removeFromDom hb x, fun y m => ?_, fun y => ?_⟩,
          h.count x - 1, by have := hc x; have := BagProofs.count_pos hb hxh; omega, ?_⟩
        · rw [domain_removeFromDom, SetData.mem_diff] at m
          have := hd y m.1
          simp only [SetData.mem_enum, List.mem_cons] at this m ⊢
          tauto
        · rw [count_removeFromDom]
          split
          · exact Nat.zero_le _
          · exact hc y
        · have pos := BagProofs.count_pos hb hxh
          have : ((↑(h.count x - 1) : Int) + 1) = (h.count x : Int) := by omega
          simp only [this, extendAt_removeFromDom hb hxh]
      · refine Or.inl (ih.mpr ⟨hb, fun y m => ?_, hc⟩)
        have := hd y m
        simp only [SetData.mem_enum, List.mem_cons] at this ⊢
        rcases this with rfl | m'
        · exact absurd m hxh
        · exact m'

theorem subBagsOn_enum (xs : List Value.{u}) :
    g.subBagsOn (SetData.enum xs) = SetData.enum ((g.subBagList xs).map .function) := by
  apply SetData.ext
  intro v
  rw [mem_subBagsOn, SetData.mem_enum, List.mem_map]
  constructor
  · rintro ⟨h, rfl, hb, hd, hc⟩
    exact ⟨h, (mem_subBagList xs).mpr ⟨hb, hd, hc⟩, rfl⟩
  · rintro ⟨h, m, rfl⟩
    obtain ⟨hb, hd, hc⟩ := (mem_subBagList xs).mp m
    exact ⟨h, rfl, hb, hd, hc⟩

theorem nodup_subBagList {xs : List Value.{u}} (hxs : xs.Nodup) : (g.subBagList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_singleton _
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hxs
    have rest := ih hxs
    have absent : ∀ f ∈ g.subBagList xs, f.IsBag ∧ ¬ f.domain.mem x := fun f m => by
      obtain ⟨hb, hd, -⟩ := (mem_subBagList xs).mp m
      exact ⟨hb, fun m' => hx (by simpa using hd x m')⟩
    have inj : ∀ f ∈ g.subBagList xs, ∀ f' ∈ g.subBagList xs, ∀ a b : Value.{u},
        extendAt x a f = extendAt x b f' → f = f' := fun f m f' m' a b e => by
      rw [← removeFromDom_extendAt (absent f m).2 a, e,
        removeFromDom_extendAt (absent f' m').2 b]
    simp only [subBagList]
    refine List.nodup_append.mpr ⟨rest, List.nodup_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩, ?_⟩
    · refine (List.nodup_range).map fun i j e => ?_
      have := congrArg (fun k => Graph.copies k x) e
      simp only [copies_extendAt, ite_true] at this
      have := Value.integer_injective this
      omega
    · refine rest.pairwise_of_forall_ne fun f m f' m' ne => ?_
      simp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      rintro _ ha _ hb rfl
      obtain ⟨i, -, e⟩ := List.mem_map.mp ha
      obtain ⟨j, -, e'⟩ := List.mem_map.mp hb
      exact ne (inj f m f' m' _ _ (e.trans e'.symm))
    · rintro f m _ hb rfl
      obtain ⟨f', m', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i, -, e⟩ := List.mem_map.mp hb
      exact (absent f m).2 (e ▸ mem_domain_extendAt_self x _ f')

theorem length_subBagList (xs : List Value.{u}) :
    (g.subBagList xs).length = (xs.map fun x => g.count x + 1).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subBagList, List.length_append, List.length_flatMap, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul, List.map_cons, List.prod_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm, Nat.mul_comm]

theorem cardinality_subBagsOn_enum {xs : List Value.{u}} (hxs : xs.Nodup) :
    (g.subBagsOn (SetData.enum xs)).cardinality = some ((xs.map fun x => g.count x + 1).prod) := by
  classical
  rw [subBagsOn_enum, SetData.cardinality_enum]
  have nd := (nodup_subBagList (g := g) hxs).map Value.function_injective
  congr 1
  convert List.toFinset_card_of_nodup nd
  rw [List.length_map, length_subBagList]

theorem cardinality_subBags (hfin : g.domain.Finite) :
    g.subBags.cardinality = some (∏ᶠ x ∈ g.domain.elements, (g.count x + 1)) := by
  classical
  obtain ⟨ys, hys⟩ := (SetData.finite_iff_enum _).mp hfin
  have hd : g.domain = SetData.enum ys.dedup := by
    rw [← hys]
    exact SetData.ext fun x => by simp
  have he : g.domain.elements = ↑ys.dedup.toFinset := by
    ext x
    rw [hd]
    simp [SetData.elements]
  rw [subBags, hd, cardinality_subBagsOn_enum (List.nodup_dedup ys), ← hd, he, finprod_mem_coe_finset,
    List.prod_toFinset _ (List.nodup_dedup ys)]

end Silmaril.Logic.Temporal.TLA.Data.Tagged.SubBagProofs
