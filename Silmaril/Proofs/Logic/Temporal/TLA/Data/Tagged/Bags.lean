module

public import Mathlib.Data.Set.Card.Arithmetic
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Bags.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Thms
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

/-! ### Extensionality, `(-)`, `\sqsubseteq` and `IsABag` -/

theorem ofFn_congr {s : SetData.{u}} {f f' : Value.{u} → Value.{u}} (he : ∀ x, s.mem x → f x = f' x) :
    ofFn s f = ofFn s f' :=
  ext_of_domain_lookup (by simp) fun x hx => by
    rw [domain_ofFn] at hx
    rw [lookup_ofFn hx, lookup_ofFn hx, he x hx]

theorem count_pos_iff (hg : g.IsBag) : 0 < g.count x ↔ g.domain.mem x :=
  ⟨fun pos => by_contra fun hx => by simp [count_of_not_mem hx] at pos, count_pos hg⟩

theorem bag_ext (hg : g.IsBag) (hh : h.IsBag) (hc : ∀ x, g.count x = h.count x) : g = h := by
  have hd : g.domain = h.domain :=
    SetData.ext fun x => by rw [← count_pos_iff hg, ← count_pos_iff hh, hc]
  refine ext_of_domain_lookup hd fun x hx => ?_
  have hx' : h.domain.mem x := hd ▸ hx
  obtain ⟨y, hy⟩ := mem_domain.mp hx
  obtain ⟨z, hz⟩ := mem_domain.mp hx'
  rw [lookup_eq_some.mpr hy, lookup_eq_some.mpr hz, ← copies_of_relates hy, ← copies_of_relates hz,
    copies_of_bag hg, copies_of_bag hh, hc]

theorem count_eq_zero_iff (hg : g.IsBag) : g.count x = 0 ↔ ¬ g.domain.mem x := by
  rw [← count_pos_iff hg]
  omega

private theorem diffCopies_of_bag (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag)
    (x : Value.{u}) : diffCopies numeric g h x = .integer ((g.count x : Int) - h.count x) := by
  unfold diffCopies
  split_ifs with hx
  · rw [copies_of_bag hg, copies_of_bag hh, Value.sub_integer]
  · rw [copies_of_bag hg, count_of_not_mem hx]
    simp

theorem mem_domain_bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (bagDiff numeric g h).domain.mem x ↔ h.count x < g.count x := by
  simp only [bagDiff, domain_ofFn, SetData.mem_sep, diffCopies_of_bag numeric hg hh, Value.lt_integer]
  rw [← count_pos_iff hg]
  omega

theorem count_bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (x : Value.{u}) :
    (bagDiff numeric g h).count x = g.count x - h.count x := by
  by_cases hx : (bagDiff numeric g h).domain.mem x
  · have hm := hx
    rw [bagDiff, domain_ofFn] at hm
    have lt := (mem_domain_bagDiff numeric hg hh).mp hx
    have hl : (bagDiff numeric g h).lookup x = some (diffCopies numeric g h x) := lookup_ofFn hm
    rw [count, copies, hl, Option.getD_some, diffCopies_of_bag numeric hg hh, Value.asInt_integer,
      Option.getD_some]
    omega
  · rw [count_of_not_mem hx]
    have := (mem_domain_bagDiff numeric hg hh).not.mp hx
    omega

theorem isBag_bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (bagDiff numeric g h).IsBag := by
  intro x y hr
  have hx : (bagDiff numeric g h).domain.mem x := mem_domain.mpr ⟨y, hr⟩
  obtain ⟨hm, rfl⟩ := relates_ofFn.mp hr
  have lt := (mem_domain_bagDiff numeric hg hh).mp hx
  refine ⟨g.count x - h.count x, by omega, ?_⟩
  rw [diffCopies_of_bag numeric hg hh]
  congr 1
  omega

theorem mem_positiveCounts (numeric : Unspecified.{u}) {v : Value.{u}} :
    (SetData.positiveCounts numeric).mem v ↔ ∃ n : Nat, 0 < n ∧ v = .integer n := by
  simp only [SetData.positiveCounts, SetData.mem_sep, SetData.mem_naturals]
  constructor
  · rintro ⟨⟨n, rfl⟩, pos⟩
    exact ⟨n, by simpa [Value.lt_integer] using pos, rfl⟩
  · rintro ⟨n, pos, rfl⟩
    exact ⟨⟨n, rfl⟩, (Value.lt_integer _ _ _).mpr (by omega)⟩

theorem isBag_iff_mem_functionSet (numeric : Unspecified.{u}) :
    g.IsBag ↔ (g.domain.functionSet (SetData.positiveCounts numeric)).mem (.function g) := by
  rw [SetData.mem_functionSet]
  constructor
  · intro hg
    exact ⟨g, rfl, rfl, fun x y hr => (mem_positiveCounts numeric).mpr (hg x y hr)⟩
  · rintro ⟨g', he, -, hr⟩
    cases Value.function_injective he
    exact fun x y r => (mem_positiveCounts numeric).mp (hr x y r)

theorem subbag_iff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    Subbag numeric g h ↔ ∀ x, g.count x ≤ h.count x := by
  constructor
  · rintro ⟨-, hle⟩ x
    by_cases hx : g.domain.mem x
    · have := hle x hx
      rwa [copies_of_bag hg, copies_of_bag hh, Value.le_integer, Value.isTrue_ofProp, Int.ofNat_le] at this
    · simp [count_of_not_mem hx]
  · intro hc
    refine ⟨fun x hx => (count_pos_iff hh).mp (Nat.lt_of_lt_of_le ((count_pos_iff hg).mpr hx) (hc x)),
      fun x _ => ?_⟩
    rw [copies_of_bag hg, copies_of_bag hh, Value.le_integer, Value.isTrue_ofProp]
    exact Int.ofNat_le.mpr (hc x)

/-! ### Value-level `DSum` -/

open Classical in
/-- The pinned `DSum` recursion with Naturals `+` on tagged values: on a finite
set where `f` stores natural numbers, `partialCount` solves it. -/
theorem partialCount_value_reference (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (f : Graph.{u}) {s : SetData.{u}} (hs : s.Finite)
    (hf : ∀ x, s.mem x → f.copies x = .integer (f.count x)) :
    Value.integer (f.partialCount s) = if s = SetData.empty then .integer 0 else
      Value.add numeric (f.copies (choice.choose s.mem))
        (.integer (f.partialCount (s.diff (SetData.enum [choice.choose s.mem])))) := by
  rw [partialCount_reference choice f hs]
  split_ifs with empty
  · rfl
  · rw [hf _ (choice.witness (nonempty_of_ne_empty empty)), Value.add_integer]
    push_cast
    rfl

open Classical in
/-- Every value-level solution of the `DSum` recursion on the subsets of a
finite set where `f` stores natural numbers is `partialCount` there. -/
theorem partialCount_value_unique (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (f : Graph.{u}) {s : SetData.{u}} (hs : s.Finite)
    (hf : ∀ x, s.mem x → f.copies x = .integer (f.count x)) (d : SetData.{u} → Value.{u})
    (hd : ∀ t, t.subset s → d t = if t = SetData.empty then .integer 0 else
      Value.add numeric (f.copies (choice.choose t.mem)) (d (t.diff (SetData.enum [choice.choose t.mem])))) :
    d s = .integer (f.partialCount s) := by
  suffices ∀ n t, t.subset s → t.elements.ncard = n → d t = .integer (f.partialCount t) from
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
    rw [hd t ht, partialCount_value_reference numeric choice f ft (fun x m => hf x (ht x m)),
      ite_eq_left empty, ite_eq_left empty]
  | succ n ih =>
    intro t ht card
    have ft : t.Finite := hs.subset ht
    by_cases empty : t = SetData.empty
    · rw [hd t ht, partialCount_value_reference numeric choice f ft (fun x m => hf x (ht x m)),
        ite_eq_left empty, ite_eq_left empty]
    · have hc := choice.witness (nonempty_of_ne_empty empty)
      rw [hd t ht, partialCount_value_reference numeric choice f ft (fun x m => hf x (ht x m)),
        ite_eq_right empty, ite_eq_right empty]
      congr 1
      apply ih
      · exact fun x m => ht x (SetData.mem_diff.mp m).1
      · rw [elements_remove, Set.ncard_sdiff_singleton_of_mem (s := t.elements) hc, card]
        rfl

/-! ### `BagUnion` -/

variable {s : SetData.{u}}

theorem mem_bagSupport :
    s.bagSupport.mem x ↔ ∃ g : Graph.{u}, s.mem (.function g) ∧ g.domain.mem x := by
  simp only [SetData.bagSupport, SetData.mem_sUnion, SetData.mem_image]
  constructor
  · rintro ⟨t, ⟨b, hb, he⟩, hx⟩
    cases hf : b.asFunction with
    | none =>
      rw [hf] at he
      cases Value.set_injective he
      exact absurd hx (ZFSet.notMem_empty _)
    | some g =>
      cases Value.asFunction_eq_some.mp hf
      rw [hf] at he
      cases Value.set_injective he
      exact ⟨g, hb, hx⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨g.domain, ⟨.function g, hg, by simp⟩, hx⟩

theorem copies_copiesFamily {b : Value.{u}} (hb : s.mem b) :
    (s.copiesFamily x).copies b = SetData.memberCopies b x := by
  simp [copies, SetData.copiesFamily, lookup_ofFn hb]

theorem count_copiesFamily (hg : s.mem (.function g)) : (s.copiesFamily x).count (.function g) = g.count x := by
  simp [count, copies_copiesFamily hg, SetData.memberCopies]

/-- The member graphs of a family, as a Lean set. -/
private theorem members_finite (hs : s.IsFiniteBagFamily) :
    {g : Graph.{u} | s.mem (.function g)}.Finite :=
  Set.Finite.preimage (f := Value.function) Value.function_injective.injOn hs.1

theorem partialCount_copiesFamily (hs : s.IsFiniteBagFamily) (x : Value.{u}) :
    (s.copiesFamily x).partialCount s = ∑ᶠ g ∈ {g : Graph.{u} | s.mem (.function g)}, g.count x := by
  unfold partialCount
  have image : s.elements = Value.function '' {g : Graph.{u} | s.mem (.function g)} := by
    ext b
    constructor
    · intro hb
      obtain ⟨g, rfl, -⟩ := hs.2 b hb
      exact ⟨g, hb, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact hg
  rw [image, finsum_mem_image Value.function_injective.injOn]
  exact finsum_mem_congr rfl fun g hg => count_copiesFamily hg

theorem count_bagUnion (hs : s.IsFiniteBagFamily) (x : Value.{u}) :
    s.bagUnion.count x = ∑ᶠ g ∈ {g : Graph.{u} | s.mem (.function g)}, g.count x := by
  by_cases hx : s.bagSupport.mem x
  · have hl : s.bagUnion.lookup x = some (.integer ((s.copiesFamily x).partialCount s)) :=
      lookup_ofFn hx
    rw [count, copies, hl, Option.getD_some, Value.asInt_integer, Option.getD_some,
      partialCount_copiesFamily hs]
    simp
  · rw [count_of_not_mem (by simpa [SetData.bagUnion] using hx)]
    refine (finsum_mem_eq_zero_of_forall_eq_zero fun g hg => count_of_not_mem fun m => hx ?_).symm
    exact mem_bagSupport.mpr ⟨g, hg, m⟩

theorem isBag_bagUnion (hs : s.IsFiniteBagFamily) : s.bagUnion.IsBag := by
  intro x y hr
  obtain ⟨hx, rfl⟩ := relates_ofFn.mp hr
  obtain ⟨g, hg, m⟩ := mem_bagSupport.mp hx
  obtain ⟨g', he, bag⟩ := hs.2 _ hg
  cases Value.function_injective he
  refine ⟨(s.copiesFamily x).partialCount s, ?_, rfl⟩
  have hgm : g ∈ {g' : Graph.{u} | s.mem (.function g')} := hg
  have fresh : g ∉ {g' : Graph.{u} | s.mem (.function g')} \ {g} := fun m' => m'.2 (Set.mem_singleton g)
  rw [partialCount_copiesFamily hs, ← Set.insert_eq_of_mem hgm, ← Set.insert_sdiff_singleton,
    finsum_mem_insert (fun g' => g'.count x) fresh (members_finite hs).sdiff]
  exact Nat.add_pos_left (count_pos bag m) _

theorem isFiniteBagFamily_enum {xs : List Value.{u}}
    (hxs : ∀ b ∈ xs, ∃ g : Graph.{u}, b = .function g ∧ g.IsBag) : (SetData.enum xs).IsFiniteBagFamily :=
  ⟨SetData.finite_enum xs, fun b hb => hxs b (by simpa using hb)⟩

theorem bagUnion_ext (hs : s.IsFiniteBagFamily) (hg : g.IsBag)
    (hc : ∀ x, ∑ᶠ g' ∈ {g' : Graph.{u} | s.mem (.function g')}, g'.count x = g.count x) :
    s.bagUnion = g :=
  bag_ext (isBag_bagUnion hs) hg fun x => by rw [count_bagUnion hs, hc]

private theorem members_enum (xs : List Graph.{u}) :
    {g : Graph.{u} | (SetData.enum (xs.map Value.function)).mem (.function g)} = {g | g ∈ xs} := by
  ext g
  simp [Value.function_injective.eq_iff]

theorem bagUnion_empty : SetData.empty.{u}.bagUnion = setToBag SetData.empty := by
  have hs : SetData.empty.{u}.IsFiniteBagFamily := isFiniteBagFamily_enum (xs := []) (by simp)
  refine bagUnion_ext hs (isBag_setToBag _) fun x => ?_
  have none : {g : Graph.{u} | SetData.empty.mem (.function g)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ m => ZFSet.notMem_empty _ m
  rw [none, finsum_mem_empty, count_setToBag]
  simp [SetData.empty, SetData.mem, ZFSet.notMem_empty]

theorem bagUnion_singleton (hg : g.IsBag) : (SetData.enum [.function g]).bagUnion = g := by
  refine bagUnion_ext (isFiniteBagFamily_enum fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    exact ⟨g, hb, hg⟩) hg fun x => ?_
  rw [show [Value.function g] = [g].map Value.function from rfl, members_enum]
  simp

theorem bagUnion_pair (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (hne : g ≠ h) :
    (SetData.enum [.function g, .function h]).bagUnion = bagSum numeric g h := by
  refine bagUnion_ext (isFiniteBagFamily_enum fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [⟨g, rfl, hg⟩, ⟨h, rfl, hh⟩]) (isBag_bagSum numeric hg hh) fun x => ?_
  rw [show [Value.function g, .function h] = [g, h].map Value.function from rfl, members_enum,
    count_bagSum numeric hg hh]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact finsum_mem_pair hne

/-- Inserting a new bag into a finite family adds it with `(+)`. -/
theorem bagUnion_union_singleton (numeric : Unspecified.{u}) (hs : s.IsFiniteBagFamily) (hg : g.IsBag)
    (hn : ¬ s.mem (.function g)) :
    ((SetData.enum [.function g]).union s).bagUnion = bagSum numeric g s.bagUnion := by
  have hs' : ((SetData.enum [.function g]).union s).IsFiniteBagFamily :=
    ⟨(SetData.finite_enum _).union hs.1, fun b hb => by
      rcases SetData.mem_union.mp hb with m | m
      · exact ⟨g, by simpa using m, hg⟩
      · exact hs.2 b m⟩
  refine bagUnion_ext hs' (isBag_bagSum numeric hg (isBag_bagUnion hs)) fun x => ?_
  have members : {g' : Graph.{u} | ((SetData.enum [.function g]).union s).mem (.function g')} =
      insert g {g' | s.mem (.function g')} := by
    ext g'
    simp [Value.function_injective.eq_iff]
  rw [members, finsum_mem_insert (fun g' => g'.count x)
      (show g ∉ {g' : Graph.{u} | s.mem (.function g')} from hn) (members_finite hs),
    count_bagSum numeric hg (isBag_bagUnion hs), count_bagUnion hs]

theorem copies_copiesFamily_of_family (hs : s.IsFiniteBagFamily) {b : Value.{u}} (hb : s.mem b) :
    (s.copiesFamily x).copies b = .integer ((s.copiesFamily x).count b) := by
  obtain ⟨g, rfl, bag⟩ := hs.2 b hb
  rw [copies_copiesFamily hb, count_copiesFamily hb]
  simpa [SetData.memberCopies] using copies_of_bag bag x

theorem lookup_bagUnion (hx : s.bagSupport.mem x) :
    s.bagUnion.lookup x = some (.integer ((s.copiesFamily x).partialCount s)) :=
  lookup_ofFn hx

end Silmaril.Logic.Temporal.TLA.Data.Tagged.BagProofs
