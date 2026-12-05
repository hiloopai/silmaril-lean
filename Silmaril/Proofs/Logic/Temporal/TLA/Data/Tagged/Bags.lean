module

public import Mathlib.Data.Set.Card.Arithmetic
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Bags.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.BagProofs

open Graph

universe u

variable {g h : Graph.{u}} {x y : Value.{u}}

theorem copies_of_relates (hr : g.relates x y) : g.copies x = y := by
  simp [copies, lookup_eq_some.mpr hr]

theorem copies_of_not_mem (hx : ¬ g.domain.mem x) : g.copies x = .integer 0 := by
  simp [copies, lookup_eq_none.mpr hx]

theorem count_of_not_mem (hx : ¬ g.domain.mem x) : g.count x = 0 := by
  simp [count, copies_of_not_mem hx]

theorem copies_of_bag (hg : g.IsBag) (x : Value.{u}) : g.copies x = .integer (g.count x) := by
  by_cases hx : g.domain.mem x
  · obtain ⟨y, hy⟩ := mem_domain.mp hx
    obtain ⟨n, -, rfl⟩ := hg x y hy
    simp [count, copies_of_relates hy]
  · simp [copies_of_not_mem hx, count]

theorem count_pos (hg : g.IsBag) (hx : g.domain.mem x) : 0 < g.count x := by
  obtain ⟨y, hy⟩ := mem_domain.mp hx
  obtain ⟨n, pos, rfl⟩ := hg x y hy
  simpa [count, copies_of_relates hy] using pos

theorem isBag_setToBag (s : SetData.{u}) : (setToBag s).IsBag := by
  intro x y hr
  exact ⟨1, Nat.one_pos, by simpa using (relates_ofFn.mp hr).2.symm⟩

open Classical in
theorem count_setToBag (s : SetData.{u}) (x : Value.{u}) :
    (setToBag s).count x = if s.mem x then 1 else 0 := by
  by_cases hx : s.mem x
  · simp [count, copies, setToBag, lookup_ofFn hx, hx]
  · rw [count_of_not_mem (by simpa [setToBag] using hx)]
    simp [hx]

theorem count_bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (x : Value.{u}) :
    (bagSum numeric g h).count x = g.count x + h.count x := by
  by_cases hx : (g.domain.union h.domain).mem x
  · simp only [count, copies, bagSum, lookup_ofFn hx, Option.getD_some]
    rw [← copies, ← copies, copies_of_bag hg, copies_of_bag hh, Value.add_integer]
    simp only [Value.asInt_integer, Option.getD_some]
    omega
  · have hx' := SetData.mem_union.not.mp hx
    rw [count_of_not_mem (by simpa [bagSum] using hx), count_of_not_mem (fun m => hx' (.inl m)),
      count_of_not_mem (fun m => hx' (.inr m))]

theorem isBag_bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (bagSum numeric g h).IsBag := by
  intro x y hr
  obtain ⟨hx, rfl⟩ := relates_ofFn.mp hr
  refine ⟨g.count x + h.count x, ?_, ?_⟩
  · rcases SetData.mem_union.mp hx with m | m
    · exact Nat.add_pos_left (count_pos hg m) _
    · exact Nat.add_pos_right _ (count_pos hh m)
  · rw [copies_of_bag hg, copies_of_bag hh, Value.add_integer]
    simp

private theorem support_count_subset (g : Graph.{u}) :
    Function.support g.count ⊆ g.domain.elements := fun x hx => by
  by_contra hd
  exact hx (count_of_not_mem hd)

/-- A finite superset of the domain gives the same total count. -/
theorem partialCount_of_superset {t : SetData.{u}} (ht : g.domain.subset t) :
    g.partialCount t = g.partialCount g.domain := by
  unfold partialCount
  have same : t.elements ∩ Function.support g.count =
      g.domain.elements ∩ Function.support g.count := by
    ext x
    constructor
    · rintro ⟨-, hs⟩
      exact ⟨support_count_subset g hs, hs⟩
    · rintro ⟨hd, hs⟩
      exact ⟨ht x hd, hs⟩
  rw [← finsum_mem_inter_support, same, finsum_mem_inter_support]

theorem bagCardinality_of_bag (hg : g.IsBag) (hfin : g.domain.Finite) :
    g.bagCardinality = some (g.partialCount g.domain) := by
  simp [bagCardinality, hg, hfin]

theorem bag_of_bagCardinality {n : Nat} (hn : g.bagCardinality = some n) :
    g.IsBag ∧ g.domain.Finite ∧ g.partialCount g.domain = n := by
  unfold bagCardinality at hn
  split_ifs at hn with hb
  exact ⟨hb.1, hb.2, Option.some.inj hn⟩

theorem bagCardinality_setToBag {s : SetData.{u}} (hs : s.Finite) :
    (setToBag s).bagCardinality = s.cardinality := by
  classical
  have dom : (setToBag s).domain = s := by simp [setToBag]
  have hfin : (setToBag s).domain.Finite := by rw [dom]; exact hs
  rw [bagCardinality_of_bag (isBag_setToBag s) hfin, SetData.cardinality_of_finite hs, dom]
  unfold partialCount
  rw [finsum_mem_congr rfl (fun x hx => by
    rw [count_setToBag, ite_eq_left (show s.mem x from hx)]), finsum_one]

theorem bagCardinality_bagSum (numeric : Unspecified.{u}) {a b : Nat}
    (hg : g.bagCardinality = some a) (hh : h.bagCardinality = some b) :
    (bagSum numeric g h).bagCardinality = some (a + b) := by
  obtain ⟨bg, fg, rfl⟩ := bag_of_bagCardinality hg
  obtain ⟨bh, fh, rfl⟩ := bag_of_bagCardinality hh
  have dom : (bagSum numeric g h).domain = g.domain.union h.domain := by simp [bagSum]
  have fu : (g.domain.union h.domain).Finite := fg.union fh
  have hfin : (bagSum numeric g h).domain.Finite := by rw [dom]; exact fu
  rw [bagCardinality_of_bag (isBag_bagSum numeric bg bh) hfin, dom]
  rw [← partialCount_of_superset (g := g) (t := g.domain.union h.domain)
      (fun _ m => SetData.mem_union.mpr (.inl m)),
    ← partialCount_of_superset (g := h) (t := g.domain.union h.domain)
      (fun _ m => SetData.mem_union.mpr (.inr m))]
  unfold partialCount
  rw [finsum_mem_congr rfl (fun x _ => count_bagSum numeric bg bh x)]
  exact congrArg some (finsum_mem_add_distrib fu)

private theorem nonempty_of_ne_empty {s : SetData.{u}} (hs : s ≠ SetData.empty) : ∃ x, s.mem x := by
  by_contra! missing
  exact hs (SetData.ext fun x =>
    ⟨fun m => (missing x m).elim, fun m => absurd m (ZFSet.notMem_empty _)⟩)

private theorem elements_remove (s : SetData.{u}) (c : Value.{u}) :
    (s.diff (SetData.enum [c])).elements = s.elements \ {c} := by
  ext y
  change (s.diff (SetData.enum [c])).mem y ↔ s.mem y ∧ y ≠ c
  simp

open Classical in
/-- `DSum` satisfies the recursion of the pinned `Sum` body on every finite set,
for every fixed choice policy. -/
theorem partialCount_reference (choice : Data.ChoicePolicy Value.{u}) (g : Graph.{u})
    {s : SetData.{u}} (hs : s.Finite) :
    g.partialCount s = if s = SetData.empty then 0 else
      g.count (choice.choose s.mem) + g.partialCount (s.diff (SetData.enum [choice.choose s.mem])) := by
  split_ifs with empty
  · subst empty
    unfold partialCount
    have : SetData.empty.{u}.elements = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ m => ZFSet.notMem_empty _ m
    rw [this, finsum_mem_empty]
  · have hc := choice.witness (nonempty_of_ne_empty empty)
    unfold partialCount
    rw [elements_remove, ← finsum_mem_insert (s := s.elements \ {choice.choose s.mem}) _
        (fun m => m.2 rfl) (Set.Finite.sdiff hs), Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (s := s.elements) hc]

open Classical in
/-- Any function satisfying the reference recursion on the subsets of a finite set
agrees with `partialCount` there. -/
theorem partialCount_unique (choice : Data.ChoicePolicy Value.{u}) (g : Graph.{u})
    {s : SetData.{u}} (hs : s.Finite) (d : SetData.{u} → Nat)
    (hd : ∀ t, t.subset s → d t = if t = SetData.empty then 0 else
      g.count (choice.choose t.mem) + d (t.diff (SetData.enum [choice.choose t.mem]))) :
    d s = g.partialCount s := by
  suffices ∀ n t, t.subset s → t.elements.ncard = n → d t = g.partialCount t from
    this _ s (fun _ m => m) rfl
  intro n
  induction n with
  | zero =>
    intro t ht card
    have ft : t.Finite := hs.subset ht
    have empty : t = SetData.empty := by
      apply SetData.ext
      intro x
      have none : t.elements = ∅ := (Set.ncard_eq_zero ft).mp card
      exact ⟨fun m => absurd (show x ∈ t.elements from m) (none ▸ Set.notMem_empty x),
        fun m => absurd m (ZFSet.notMem_empty _)⟩
    rw [hd t ht, partialCount_reference choice g ft, ite_eq_left empty, ite_eq_left empty]
  | succ n ih =>
    intro t ht card
    have ft : t.Finite := hs.subset ht
    by_cases empty : t = SetData.empty
    · rw [hd t ht, partialCount_reference choice g ft, ite_eq_left empty, ite_eq_left empty]
    · have hc := choice.witness (nonempty_of_ne_empty empty)
      rw [hd t ht, partialCount_reference choice g ft, ite_eq_right empty, ite_eq_right empty]
      congr 1
      apply ih
      · exact fun x m => ht x (SetData.mem_diff.mp m).1
      · rw [elements_remove, Set.ncard_sdiff_singleton_of_mem (s := t.elements) hc, card]
        rfl

end Silmaril.Logic.Temporal.TLA.Data.Tagged.BagProofs
