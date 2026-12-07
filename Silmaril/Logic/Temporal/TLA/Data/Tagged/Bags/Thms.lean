module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Bags.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Bags
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.BagOfAll
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.SubBag

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Graph

variable {g h : Graph.{u}} {x y : Value.{u}}

/-! ### `CopiesIn` and positive multiplicities -/

theorem copies_of_relates (hr : g.relates x y) : g.copies x = y :=
  BagProofs.copies_of_relates hr

/-- An absent member has no copies, including in a graph that is not a bag. -/
theorem copies_of_not_mem (hx : ¬ g.domain.mem x) : g.copies x = .integer 0 :=
  BagProofs.copies_of_not_mem hx

theorem count_of_not_mem (hx : ¬ g.domain.mem x) : g.count x = 0 :=
  BagProofs.count_of_not_mem hx

theorem IsBag.copies (hg : g.IsBag) (x : Value.{u}) : g.copies x = .integer (g.count x) :=
  BagProofs.copies_of_bag hg x

theorem IsBag.count_pos (hg : g.IsBag) (hx : g.domain.mem x) : 0 < g.count x :=
  BagProofs.count_pos hg hx

/-! ### `SetToBag` -/

@[simp] theorem domain_setToBag (s : SetData.{u}) : (setToBag s).domain = s := by
  simp [setToBag]

theorem isBag_setToBag (s : SetData.{u}) : (setToBag s).IsBag :=
  BagProofs.isBag_setToBag s

open Classical in
theorem count_setToBag (s : SetData.{u}) (x : Value.{u}) :
    (setToBag s).count x = if s.mem x then 1 else 0 :=
  BagProofs.count_setToBag s x

/-! ### `(+)` -/

@[simp] theorem domain_bagSum (numeric : Unspecified.{u}) (g h : Graph.{u}) :
    (bagSum numeric g h).domain = g.domain.union h.domain := by
  simp [bagSum]

theorem IsBag.bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (Graph.bagSum numeric g h).IsBag :=
  BagProofs.isBag_bagSum numeric hg hh

/-- Counts add pointwise, so a member of both operands is counted twice. -/
theorem count_bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (x : Value.{u}) :
    (bagSum numeric g h).count x = g.count x + h.count x :=
  BagProofs.count_bagSum numeric hg hh x

/-! ### Extensionality -/

/-- A bag's domain is exactly its set of keys with a positive count. -/
theorem IsBag.count_pos_iff (hg : g.IsBag) : 0 < g.count x ↔ g.domain.mem x :=
  BagProofs.count_pos_iff hg

/-- Bags with the same counts are equal. -/
theorem IsBag.ext (hg : g.IsBag) (hh : h.IsBag) (hc : ∀ x, g.count x = h.count x) : g = h :=
  BagProofs.bag_ext hg hh hc

/-! ### `IsABag` -/

theorem _root_.Silmaril.Logic.Temporal.TLA.Data.Tagged.SetData.mem_positiveCounts
    (numeric : Unspecified.{u}) {v : Value.{u}} :
    (SetData.positiveCounts numeric).mem v ↔ ∃ n : Nat, 0 < n ∧ v = .integer n :=
  BagProofs.mem_positiveCounts numeric

/-- The pinned body `B \in [DOMAIN B -> {n \in Nat : n > 0}]` holds of a graph
exactly when it is a bag, for every `numeric` policy. -/
theorem isBag_iff_mem_functionSet (numeric : Unspecified.{u}) :
    g.IsBag ↔ (g.domain.functionSet (SetData.positiveCounts numeric)).mem (.function g) :=
  BagProofs.isBag_iff_mem_functionSet numeric

/-! ### `(-)` -/

/-- Only keys of the left operand remain, for arbitrary graphs. -/
theorem domain_bagDiff_subset (numeric : Unspecified.{u}) (g h : Graph.{u}) :
    (bagDiff numeric g h).domain.subset g.domain :=
  fun x hx => by
    simp only [bagDiff, domain_ofFn, SetData.mem_sep] at hx
    exact hx.1

/-- A key remains exactly when the right operand has fewer copies of it. -/
theorem mem_domain_bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (bagDiff numeric g h).domain.mem x ↔ h.count x < g.count x :=
  BagProofs.mem_domain_bagDiff numeric hg hh

/-- Counts subtract pointwise, truncated at zero. -/
theorem count_bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (x : Value.{u}) :
    (bagDiff numeric g h).count x = g.count x - h.count x :=
  BagProofs.count_bagDiff numeric hg hh x

theorem IsBag.bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (Graph.bagDiff numeric g h).IsBag :=
  BagProofs.isBag_bagDiff numeric hg hh

/-- A key with at least as many copies on the right is eliminated. -/
theorem not_mem_bagDiff_of_le (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag)
    (hle : g.count x ≤ h.count x) : ¬ (bagDiff numeric g h).domain.mem x := by
  rw [mem_domain_bagDiff numeric hg hh]
  omega

/-- A key absent from the right operand keeps its count. -/
theorem count_bagDiff_of_not_mem (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag)
    (hx : ¬ h.domain.mem x) : (bagDiff numeric g h).count x = g.count x := by
  rw [count_bagDiff numeric hg hh, count_of_not_mem hx, Nat.sub_zero]

/-- `(B1 (+) B2) (-) B2 = B1` on bags. -/
theorem bagDiff_bagSum (numeric numeric' : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    bagDiff numeric (bagSum numeric' g h) h = g :=
  ((hg.bagSum numeric' hh).bagDiff numeric hh).ext hg fun x => by
    rw [count_bagDiff numeric (hg.bagSum numeric' hh) hh, count_bagSum numeric' hg hh, Nat.add_sub_cancel]

/-- `B (-) B = EmptyBag` on bags. -/
theorem bagDiff_self (numeric : Unspecified.{u}) (hg : g.IsBag) :
    bagDiff numeric g g = setToBag SetData.empty :=
  (hg.bagDiff numeric hg).ext (isBag_setToBag _) fun x => by
    rw [count_bagDiff numeric hg hg, Nat.sub_self, count_setToBag]
    simp [SetData.empty, SetData.mem]

/-! ### `\sqsubseteq` -/

/-- On bags the pinned body states that every count is at most the right count. -/
theorem subbag_iff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    Subbag numeric g h ↔ ∀ x, g.count x ≤ h.count x :=
  BagProofs.subbag_iff numeric hg hh

theorem subbag_bagDiff (numeric numeric' : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    Subbag numeric (bagDiff numeric' g h) g :=
  (subbag_iff numeric (hg.bagDiff numeric' hh) hg).mpr fun x => by
    rw [count_bagDiff numeric' hg hh]
    exact Nat.sub_le _ _

theorem subbag_bagSum (numeric numeric' : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    Subbag numeric g (bagSum numeric' g h) :=
  (subbag_iff numeric hg (hg.bagSum numeric' hh)).mpr fun x => by
    rw [count_bagSum numeric' hg hh]
    exact Nat.le_add_right _ _

theorem Subbag.antisymm {numeric : Unspecified.{u}} (hg : g.IsBag) (hh : h.IsBag)
    (gh : Subbag numeric g h) (hg' : Subbag numeric h g) : g = h :=
  hg.ext hh fun x =>
    Nat.le_antisymm ((subbag_iff numeric hg hh).mp gh x) ((subbag_iff numeric hh hg).mp hg' x)

/-! ### `BagCardinality` -/

theorem bagCardinality_of_bag (hg : g.IsBag) (hfin : g.domain.Finite) :
    g.bagCardinality = some (g.partialCount g.domain) :=
  BagProofs.bagCardinality_of_bag hg hfin

theorem bagCardinality_of_infinite (hfin : ¬ g.domain.Finite) : g.bagCardinality = none := by
  simp [bagCardinality, hfin]

theorem bagCardinality_of_not_bag (hg : ¬ g.IsBag) : g.bagCardinality = none := by
  simp [bagCardinality, hg]

theorem bagCardinality_setToBag {s : SetData.{u}} (hs : s.Finite) :
    (setToBag s).bagCardinality = s.cardinality :=
  BagProofs.bagCardinality_setToBag hs

/-- `EmptyBag == SetToBag({})` has cardinality zero. -/
theorem bagCardinality_emptyBag : (setToBag SetData.empty.{u}).bagCardinality = some 0 := by
  rw [bagCardinality_setToBag (s := SetData.empty) (SetData.finite_enum []), SetData.cardinality_empty]

theorem bagCardinality_bagSum (numeric : Unspecified.{u}) {a b : Nat}
    (hg : g.bagCardinality = some a) (hh : h.bagCardinality = some b) :
    (bagSum numeric g h).bagCardinality = some (a + b) :=
  BagProofs.bagCardinality_bagSum numeric hg hh

open Classical in
/-- `partialCount` satisfies the `DSum` recursion of the pinned `Sum` body on
every finite set. Any fixed choice policy gives the same total. -/
theorem partialCount_reference (choice : Data.ChoicePolicy Value.{u}) (g : Graph.{u})
    {s : SetData.{u}} (hs : s.Finite) :
    g.partialCount s = if s = SetData.empty then 0 else
      g.count (choice.choose s.mem) + g.partialCount (s.diff (SetData.enum [choice.choose s.mem])) :=
  BagProofs.partialCount_reference choice g hs

open Classical in
/-- Every solution of the `DSum` recursion on the subsets of a finite domain
has the value `partialCount` on that domain. -/
theorem partialCount_unique (choice : Data.ChoicePolicy Value.{u}) (g : Graph.{u})
    {s : SetData.{u}} (hs : s.Finite) (d : SetData.{u} → Nat)
    (hd : ∀ t, t.subset s → d t = if t = SetData.empty then 0 else
      g.count (choice.choose t.mem) + d (t.diff (SetData.enum [choice.choose t.mem]))) :
    d s = g.partialCount s :=
  BagProofs.partialCount_unique choice g hs d hd

open Classical in
/-- The `DSum` recursion on tagged values with Naturals `+`: where `f` stores
natural numbers on a finite set, `partialCount` solves it for any `numeric`
policy and fixed choice policy. -/
theorem partialCount_value_reference (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (f : Graph.{u}) {s : SetData.{u}} (hs : s.Finite)
    (hf : ∀ x, s.mem x → f.copies x = .integer (f.count x)) :
    Value.integer (f.partialCount s) = if s = SetData.empty then .integer 0 else
      Value.add numeric (f.copies (choice.choose s.mem))
        (.integer (f.partialCount (s.diff (SetData.enum [choice.choose s.mem])))) :=
  BagProofs.partialCount_value_reference numeric choice f hs hf

open Classical in
/-- Every value-level solution of the `DSum` recursion on the subsets of such a
set is `partialCount` there. -/
theorem partialCount_value_unique (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (f : Graph.{u}) {s : SetData.{u}} (hs : s.Finite)
    (hf : ∀ x, s.mem x → f.copies x = .integer (f.count x)) (d : SetData.{u} → Value.{u})
    (hd : ∀ t, t.subset s → d t = if t = SetData.empty then .integer 0 else
      Value.add numeric (f.copies (choice.choose t.mem)) (d (t.diff (SetData.enum [choice.choose t.mem])))) :
    d s = .integer (f.partialCount s) :=
  BagProofs.partialCount_value_unique numeric choice f hs hf d hd

end Graph

/-! ### `BagUnion` -/

namespace SetData

variable {s : SetData.{u}} {g h : Graph.{u}} {x : Value.{u}}

/-- `UNION {BagToSet(B) : B \in S}`: the keys of the function members. -/
theorem mem_bagSupport : s.bagSupport.mem x ↔ ∃ g : Graph.{u}, s.mem (.function g) ∧ g.domain.mem x :=
  BagProofs.mem_bagSupport

@[simp] theorem domain_bagUnion (s : SetData.{u}) : s.bagUnion.domain = s.bagSupport := by
  simp [bagUnion]

/-- A key in no member's domain has no copies, for any family. -/
theorem count_bagUnion_of_not_mem (hx : ¬ s.bagSupport.mem x) : s.bagUnion.count x = 0 :=
  Graph.count_of_not_mem (by simpa using hx)

/-- On a finite family of bags each count is the sum of the members' counts.
The sum ranges over the distinct members, so a repeated set member counts once. -/
theorem count_bagUnion (hs : s.IsFiniteBagFamily) (x : Value.{u}) :
    s.bagUnion.count x = ∑ᶠ g ∈ {g : Graph.{u} | s.mem (.function g)}, g.count x :=
  BagProofs.count_bagUnion hs x

theorem IsFiniteBagFamily.isBag_bagUnion (hs : s.IsFiniteBagFamily) : s.bagUnion.IsBag :=
  BagProofs.isBag_bagUnion hs

theorem isFiniteBagFamily_enum {xs : List Value.{u}}
    (hxs : ∀ b ∈ xs, ∃ g : Graph.{u}, b = .function g ∧ g.IsBag) : (enum xs).IsFiniteBagFamily :=
  BagProofs.isFiniteBagFamily_enum hxs

/-- `BagUnion({}) = EmptyBag`. -/
theorem bagUnion_empty : empty.{u}.bagUnion = Graph.setToBag empty :=
  BagProofs.bagUnion_empty

/-- `BagUnion({B}) = B` on a bag. -/
theorem bagUnion_singleton (hg : g.IsBag) : (enum [.function g]).bagUnion = g :=
  BagProofs.bagUnion_singleton hg

/-- `BagUnion({B, B}) = B`: the set has one member, so the bag is not doubled. -/
theorem bagUnion_pair_self (hg : g.IsBag) : (enum [.function g, .function g]).bagUnion = g := by
  rw [show enum [.function g, .function g] = enum [.function g] from ext fun _ => by simp]
  exact bagUnion_singleton hg

/-- Two distinct bags unite to their bag sum. -/
theorem bagUnion_pair (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (hne : g ≠ h) :
    (enum [.function g, .function h]).bagUnion = Graph.bagSum numeric g h :=
  BagProofs.bagUnion_pair numeric hg hh hne

/-- Adding a new bag to a finite family of bags adds it with `(+)`. -/
theorem bagUnion_union_singleton (numeric : Unspecified.{u}) (hs : s.IsFiniteBagFamily) (hg : g.IsBag)
    (hn : ¬ s.mem (.function g)) :
    ((enum [.function g]).union s).bagUnion = Graph.bagSum numeric g s.bagUnion :=
  BagProofs.bagUnion_union_singleton numeric hs hg hn

/-- The `Sum` argument `[B \in S |-> IF BagIn(e, B) THEN B[e] ELSE 0]` reads
`CopiesIn(e, B)` at each function member. -/
theorem copies_copiesFamily {b : Value.{u}} (hb : s.mem b) :
    (s.copiesFamily x).copies b = memberCopies b x :=
  BagProofs.copies_copiesFamily hb

@[simp] theorem memberCopies_function (g : Graph.{u}) (x : Value.{u}) :
    memberCopies (.function g) x = g.copies x := by
  simp [memberCopies]

open Classical in
/-- The pinned body on a finite family of bags: at a key of the union of
domains, the stored value solves the `DSum` recursion of `Sum` over
`[B \in S |-> IF BagIn(e, B) THEN B[e] ELSE 0]`, for any `numeric` and choice
policy. -/
theorem bagUnion_reference (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (hs : s.IsFiniteBagFamily) (hx : s.bagSupport.mem x) :
    ∃ d : SetData.{u} → Value.{u}, s.bagUnion.lookup x = some (d s) ∧
      ∀ t, t.subset s → d t = if t = empty then .integer 0 else
        Value.add numeric ((s.copiesFamily x).copies (choice.choose t.mem))
          (d (t.diff (enum [choice.choose t.mem]))) :=
  ⟨fun t => .integer ((s.copiesFamily x).partialCount t), BagProofs.lookup_bagUnion hx, fun _ ht =>
    Graph.partialCount_value_reference numeric choice _ (hs.1.subset ht)
      fun b hb => BagProofs.copies_copiesFamily_of_family hs (ht b hb)⟩

open Classical in
/-- Every solution of that recursion gives the stored value, so the pinned
`Sum` is determined on the guarded domain. -/
theorem bagUnion_reference_unique (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (hs : s.IsFiniteBagFamily) (hx : s.bagSupport.mem x) (d : SetData.{u} → Value.{u})
    (hd : ∀ t, t.subset s → d t = if t = empty then .integer 0 else
      Value.add numeric ((s.copiesFamily x).copies (choice.choose t.mem))
        (d (t.diff (enum [choice.choose t.mem])))) :
    s.bagUnion.lookup x = some (d s) := by
  rw [BagProofs.lookup_bagUnion hx, Graph.partialCount_value_unique numeric choice _ hs.1
    (fun b hb => BagProofs.copies_copiesFamily_of_family hs hb) d hd]

end SetData

/-! ### `BagOfAll`

`F` is any function on values. `F ⁻¹' {e}` is the set of keys `d` with
`F(d) = e`, and a count is zero off the domain, so the sums below range over
the keys of the bag. -/

namespace Graph

variable {F G : Value.{u} → Value.{u}} {g h : Graph.{u}} {d e : Value.{u}}

/-- `{F(d) : d \in BagToSet(B)}`. -/
theorem domain_bagOfAll (F : Value.{u} → Value.{u}) (g : Graph.{u}) :
    (g.bagOfAll F).domain = g.domain.image F :=
  BagOfAllProofs.domain_bagOfAll F g

/-- The `Sum` argument at `e` keeps the copies of the keys with `F(d) = e`. -/
theorem count_fiberCopies (hd : g.domain.mem d) :
    (g.fiberCopies F e).count d = open Classical in if F d = e then g.count d else 0 :=
  BagOfAllProofs.count_fiberCopies hd

/-- Pushforward: the count of `e` is the sum of the counts of the keys that
`F` sends to `e`, so a noninjective `F` adds the multiplicities it merges.
This holds for every graph and every `F`. -/
theorem count_bagOfAll (F : Value.{u} → Value.{u}) (g : Graph.{u}) (e : Value.{u}) :
    (g.bagOfAll F).count e = ∑ᶠ d ∈ F ⁻¹' {e}, g.count d :=
  BagOfAllProofs.count_bagOfAll F g e

/-- A value that `F` reaches from no key has no copies. -/
theorem count_bagOfAll_of_not_mem (he : ¬ (g.domain.image F).mem e) : (g.bagOfAll F).count e = 0 :=
  count_of_not_mem (by rwa [domain_bagOfAll])

/-- On a set listed without repetition, `DSum` is a list sum. -/
theorem partialCount_enum (g : Graph.{u}) {xs : List Value.{u}} (hxs : xs.Nodup) :
    g.partialCount (SetData.enum xs) = (xs.map g.count).sum :=
  BagOfAllProofs.partialCount_enum g hxs

open Classical in
/-- On a domain listed without repetition, a count is a list sum over the
keys with that value. -/
theorem count_bagOfAll_enum {xs : List Value.{u}} (hxs : xs.Nodup) (hd : g.domain = SetData.enum xs)
    (F : Value.{u} → Value.{u}) (e : Value.{u}) :
    (g.bagOfAll F).count e = ((xs.filter fun d => F d = e).map g.count).sum :=
  BagOfAllProofs.count_bagOfAll_enum hxs hd F e

/-- The result is a bag when the bag's keys with each value are finitely
many, as the pinned comment states, even if the domain is infinite. -/
theorem IsBag.bagOfAll (hg : g.IsBag) (hF : ∀ e, (F ⁻¹' {e} ∩ g.domain.elements).Finite) :
    (g.bagOfAll F).IsBag :=
  BagOfAllProofs.isBag_bagOfAll hg hF

theorem IsBag.bagOfAll_of_finite (hg : g.IsBag) (hfin : g.domain.Finite) : (g.bagOfAll F).IsBag :=
  BagOfAllProofs.isBag_bagOfAll_of_finite hg hfin

/-- An injective `F` keeps each multiplicity. -/
theorem count_bagOfAll_of_injOn (hinj : Set.InjOn F g.domain.elements) (hd : g.domain.mem d) :
    (g.bagOfAll F).count (F d) = g.count d :=
  BagOfAllProofs.count_bagOfAll_of_injOn hinj hd

/-- `BagOfAll(LAMBDA x : x, B) = B` on every bag. -/
theorem IsBag.bagOfAll_id (hg : g.IsBag) : g.bagOfAll id = g :=
  BagOfAllProofs.bagOfAll_id hg

/-- `BagOfAll(F, EmptyBag) = EmptyBag`. -/
theorem bagOfAll_emptyBag (F : Value.{u} → Value.{u}) :
    (setToBag SetData.empty).bagOfAll F = setToBag SetData.empty :=
  BagOfAllProofs.bagOfAll_emptyBag F

/-- Mapping keeps the total multiplicity of a finite bag. -/
theorem IsBag.bagCardinality_bagOfAll (hg : g.IsBag) (hfin : g.domain.Finite) :
    (g.bagOfAll F).bagCardinality = g.bagCardinality :=
  BagOfAllProofs.bagCardinality_bagOfAll hg hfin

/-- `BagOfAll(G, BagOfAll(F, B)) = BagOfAll(LAMBDA x : G(F(x)), B)` on a finite bag. -/
theorem IsBag.bagOfAll_comp (hg : g.IsBag) (hfin : g.domain.Finite) :
    (g.bagOfAll F).bagOfAll G = g.bagOfAll (G ∘ F) :=
  BagOfAllProofs.bagOfAll_comp hg hfin

/-- `BagOfAll(F, B1 (+) B2) = BagOfAll(F, B1) (+) BagOfAll(F, B2)` on finite bags. -/
theorem IsBag.bagOfAll_bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag)
    (fg : g.domain.Finite) (fh : h.domain.Finite) :
    (Graph.bagSum numeric g h).bagOfAll F = Graph.bagSum numeric (g.bagOfAll F) (h.bagOfAll F) :=
  BagOfAllProofs.bagOfAll_bagSum numeric hg hh fg fh

open Classical in
/-- The pinned body on a bag with a finite domain: at each value of `F`, the
stored value solves the `DSum` recursion of `Sum` over
`[d \in BagToSet(B) |-> IF F(d) = e THEN B[d] ELSE 0]`, for any `numeric`
and choice policy. -/
theorem bagOfAll_reference (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (hg : g.IsBag) (hfin : g.domain.Finite) (he : (g.domain.image F).mem e) :
    ∃ dsum : SetData.{u} → Value.{u}, (g.bagOfAll F).lookup e = some (dsum g.domain) ∧
      ∀ t, t.subset g.domain → dsum t = if t = SetData.empty then .integer 0 else
        Value.add numeric ((g.fiberCopies F e).copies (choice.choose t.mem))
          (dsum (t.diff (SetData.enum [choice.choose t.mem]))) :=
  BagOfAllProofs.bagOfAll_reference numeric choice hg hfin he

open Classical in
/-- Every solution of that recursion gives the stored value. -/
theorem bagOfAll_reference_unique (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (hg : g.IsBag) (hfin : g.domain.Finite) (he : (g.domain.image F).mem e) (dsum : SetData.{u} → Value.{u})
    (hd : ∀ t, t.subset g.domain → dsum t = if t = SetData.empty then .integer 0 else
      Value.add numeric ((g.fiberCopies F e).copies (choice.choose t.mem))
        (dsum (t.diff (SetData.enum [choice.choose t.mem])))) :
    (g.bagOfAll F).lookup e = some (dsum g.domain) :=
  BagOfAllProofs.bagOfAll_reference_unique numeric choice hg hfin he dsum hd

end Graph

/-! ### `SubBag`

`subBags` is the book's set of subbags for every graph. The pinned `RSB`
recursion is stated by `SolvesSubBagRecursion`. -/

namespace Graph

variable {g h : Graph.{u}} {v x : Value.{u}} {t : SetData.{u}}

/-- The bags with keys in `t` whose counts are bounded by `g`'s. -/
theorem mem_subBagsOn : (g.subBagsOn t).mem v ↔
    ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ h.domain.subset t ∧ ∀ x, h.count x ≤ g.count x :=
  SubBagProofs.mem_subBagsOn

/-- A member of `SubBag(B)` is exactly a bag whose counts are bounded by
`B`'s, for every graph. A key absent from `B` has count `0`, so it is absent
from every member. -/
theorem mem_subBags : g.subBags.mem v ↔
    ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ ∀ x, h.count x ≤ g.count x :=
  SubBagProofs.mem_subBags

/-- On a bag, the members are the bags `SB` with `SB \sqsubseteq B` by the
pinned body, for every `numeric` policy. -/
theorem mem_subBags_iff_subbag (numeric : Unspecified.{u}) (hg : g.IsBag) : g.subBags.mem v ↔
    ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ Subbag numeric h g :=
  SubBagProofs.mem_subBags_iff_subbag numeric hg

theorem IsBag.self_mem_subBags (hg : g.IsBag) : g.subBags.mem (.function g) :=
  SubBagProofs.self_mem_subBags hg

/-- `<< >>` is `EmptyBag`, a member of every `SubBag(B)`. -/
theorem tuple_nil_eq_emptyBag : Value.tuple ([] : List Value.{u}) = .function (setToBag SetData.empty) :=
  SubBagProofs.tuple_nil_eq_emptyBag

theorem emptyBag_mem_subBags (g : Graph.{u}) : g.subBags.mem (.function (setToBag SetData.empty)) :=
  SubBagProofs.emptyBag_mem_subBags g

/-- `BB = << >>` exactly when `BB` has no keys. -/
theorem function_eq_tuple_nil : Value.function g = Value.tuple [] ↔ g.domain = SetData.empty :=
  SubBagProofs.function_eq_tuple_nil

/-- `SubBag(EmptyBag) = {EmptyBag}`, and more generally the subbags with no keys. -/
theorem subBagsOn_empty : g.subBagsOn SetData.empty = SetData.enum [Value.tuple []] :=
  SubBagProofs.subBagsOn_empty

/-- `Combine(x, BagSet)`: either a member of `BagSet`, or a function member
extended by `1..B[x]` copies of `x`. -/
theorem mem_combine {s : SetData.{u}} : (g.combine x s).mem v ↔ s.mem v ∨
    ∃ f : Graph.{u}, s.mem (.function f) ∧ ∃ i : Int, 1 ≤ i ∧ i ≤ g.count x ∧
      v = .function (extendAt x (.integer i) f) :=
  SubBagProofs.mem_combine

/-- The `Combine` step for any key `x` of `t`, for every graph `g`. -/
theorem subBagsOn_remove (hx : t.mem x) :
    g.subBagsOn t = g.combine x (g.subBagsOn (t.diff (SetData.enum [x]))) :=
  SubBagProofs.subBagsOn_remove hx

/-- The count-bounded enumeration lists exactly the subbags with keys in the list. -/
theorem mem_subBagList (xs : List Value.{u}) :
    h ∈ g.subBagList xs ↔ h.IsBag ∧ h.domain.subset (SetData.enum xs) ∧ ∀ y, h.count y ≤ g.count y :=
  SubBagProofs.mem_subBagList xs

theorem subBagsOn_enum (xs : List Value.{u}) :
    g.subBagsOn (SetData.enum xs) = SetData.enum ((g.subBagList xs).map .function) :=
  SubBagProofs.subBagsOn_enum xs

/-- On keys listed without repetition, the enumeration has no repetition. -/
theorem nodup_subBagList {xs : List Value.{u}} (hxs : xs.Nodup) : (g.subBagList xs).Nodup :=
  SubBagProofs.nodup_subBagList hxs

theorem length_subBagList (xs : List Value.{u}) :
    (g.subBagList xs).length = (xs.map fun x => g.count x + 1).prod :=
  SubBagProofs.length_subBagList xs

theorem cardinality_subBagsOn_enum {xs : List Value.{u}} (hxs : xs.Nodup) :
    (g.subBagsOn (SetData.enum xs)).cardinality = some ((xs.map fun x => g.count x + 1).prod) :=
  SubBagProofs.cardinality_subBagsOn_enum hxs

/-- Product law: a graph with a finite domain has `∏ (count + 1)` subbags. -/
theorem cardinality_subBags (hfin : g.domain.Finite) :
    g.subBags.cardinality = some (∏ᶠ x ∈ g.domain.elements, (g.count x + 1)) :=
  SubBagProofs.cardinality_subBags hfin

/-- On a bag with a finite domain, the pinned `Biggest` is the largest count,
or `0` for the empty bag, for any `numeric` and choice policy. -/
theorem biggest_of_bag (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u}) (hg : g.IsBag)
    (hfin : g.domain.Finite) :
    ∃ n : Nat, g.biggest numeric choice = .integer n ∧ (∀ x, g.count x ≤ n) ∧
      (n = 0 ∨ ∃ x, g.domain.mem x ∧ g.count x = n) :=
  SubBagProofs.biggest_of_bag numeric choice hg hfin

/-- The `CHOOSE` in `Biggest` is determined on a finite bag. -/
theorem biggest_eq (numeric numeric' : Unspecified.{u}) (choice choice' : Data.ChoicePolicy Value.{u})
    (hg : g.IsBag) (hfin : g.domain.Finite) : g.biggest numeric choice = g.biggest numeric' choice' :=
  SubBagProofs.biggest_eq numeric numeric' choice choice' hg hfin

theorem mem_rsbDomain {biggest : Int} : (g.rsbDomain biggest).mem (.function h) ↔
    h.domain.subset g.domain ∧ ∀ x y, h.relates x y → ∃ k : Int, y = .integer k ∧ 1 ≤ k ∧ k ≤ biggest :=
  SubBagProofs.mem_rsbDomain

/-- A bag whose counts are at most `biggest` is in the domain of `RSB`. -/
theorem mem_rsbDomain_self (hg : g.IsBag) {biggest : Int} (hbig : ∀ x, (g.count x : Int) ≤ biggest) :
    (g.rsbDomain biggest).mem (.function g) :=
  SubBagProofs.mem_rsbDomain_self hg hbig

/-- A key with a zero multiplicity puts `B` outside the domain of `RSB`, so
`RSB[B]` is not determined by the pinned body. -/
theorem not_mem_rsbDomain_of_zero (hx : g.relates x (.integer 0)) {biggest : Int} :
    ¬ (g.rsbDomain biggest).mem (.function g) :=
  SubBagProofs.not_mem_rsbDomain_of_zero hx

/-- `BB ↦ subBagsOn g (DOMAIN BB)` solves the pinned `RSB` equation, for every
graph, choice policy and bound. -/
theorem subBag_reference (choice : Data.ChoicePolicy Value.{u}) (biggest : Int) :
    g.SolvesSubBagRecursion choice biggest fun bb => g.subBagsOn bb.domain :=
  SubBagProofs.solves_reference choice biggest

/-- On a finite domain, every solution of the `RSB` equation, for any choice
policy, is `subBagsOn g (DOMAIN BB)` at each `BB` in the domain of `RSB`. -/
theorem subBag_reference_unique_at (choice : Data.ChoicePolicy Value.{u}) {biggest : Int}
    (hfin : g.domain.Finite) {rsb : Graph.{u} → SetData.{u}} (hrsb : g.SolvesSubBagRecursion choice biggest rsb)
    {bb : Graph.{u}} (hbb : (g.rsbDomain biggest).mem (.function bb)) :
    rsb bb = g.subBagsOn bb.domain :=
  SubBagProofs.solves_unique choice hfin hrsb hbb

/-- On a bag with a finite domain, `RSB[B]` is `SubBag(B)` for every solution,
every choice policy and every bound at least the largest count, such as the
pinned `Biggest` (`biggest_of_bag`). -/
theorem subBag_reference_unique (choice : Data.ChoicePolicy Value.{u}) (hg : g.IsBag) (hfin : g.domain.Finite)
    {biggest : Int} (hbig : ∀ x, (g.count x : Int) ≤ biggest) {rsb : Graph.{u} → SetData.{u}}
    (hrsb : g.SolvesSubBagRecursion choice biggest rsb) : rsb g = g.subBags :=
  subBag_reference_unique_at choice hfin hrsb (mem_rsbDomain_self hg hbig)

/-- On a bag with an infinite domain the recursion never reaches `<< >>`: the
subbags with finite domains also solve it, and differ from `SubBag(B)` at `B`.
So the pinned body does not determine `SubBag(B)` there, even when every count
is bounded. -/
theorem subBag_reference_not_unique (choice : Data.ChoicePolicy Value.{u}) (biggest : Int) (hg : g.IsBag)
    (hinf : ¬ g.domain.Finite) :
    ∃ rsb : Graph.{u} → SetData.{u}, g.SolvesSubBagRecursion choice biggest rsb ∧ rsb g ≠ g.subBags :=
  SubBagProofs.solves_not_unique choice biggest hg hinf

end Graph

namespace Value

variable (invalid : BagPolicy.{u}) {v : Value.{u}}

theorem bagCardinality_function {g : Graph.{u}} {n : Nat} (h : g.bagCardinality = some n) :
    bagCardinality invalid (function g) = integer (Int.ofNat n) := by
  simp [bagCardinality, h]

theorem bagCardinality_undefined {g : Graph.{u}} (h : g.bagCardinality = none) :
    bagCardinality invalid (function g) = invalid .bagCardinality (function g) := by
  simp [bagCardinality, h]

theorem bagCardinality_nonfunction (h : v.asFunction = none) :
    bagCardinality invalid v = invalid .bagCardinality v := by
  simp [bagCardinality, h]

theorem bagUnion_family {s : SetData.{u}} (hs : s.IsFiniteBagFamily) :
    bagUnion invalid (set s) = function s.bagUnion := by
  simp [bagUnion, hs]

/-- Infinite families and families with a member that is not a bag reach the policy. -/
theorem bagUnion_undefined {s : SetData.{u}} (hs : ¬ s.IsFiniteBagFamily) :
    bagUnion invalid (set s) = invalid .bagUnion (set s) := by
  simp [bagUnion, hs]

theorem bagUnion_nonset (h : v.asSet = none) : bagUnion invalid v = invalid .bagUnion v := by
  simp [bagUnion, h]


variable {F : Value.{u} → Value.{u}}

theorem bagOfAll_function {g : Graph.{u}} (hg : g.IsBag) (hfin : g.domain.Finite) :
    bagOfAll F (function g) = some (function (g.bagOfAll F)) := by
  simp [bagOfAll, hg, hfin]

/-- A function that is not a bag or has an infinite domain is outside the guarded domain. -/
theorem bagOfAll_undefined {g : Graph.{u}} (h : ¬ (g.IsBag ∧ g.domain.Finite)) :
    bagOfAll F (function g) = none := by
  simp [bagOfAll, h]

theorem bagOfAll_nonfunction (h : v.asFunction = none) : bagOfAll F v = none := by
  simp [bagOfAll, h]

theorem subBag_function {g : Graph.{u}} (hg : g.IsBag) (hfin : g.domain.Finite) :
    subBag invalid (function g) = set g.subBags := by
  simp [subBag, hg, hfin]

/-- A function that is not a bag, or has an infinite domain, reaches the policy. -/
theorem subBag_undefined {g : Graph.{u}} (h : ¬ (g.IsBag ∧ g.domain.Finite)) :
    subBag invalid (function g) = invalid .subBag (function g) := by
  simp [subBag, h]

theorem subBag_nonfunction (h : v.asFunction = none) : subBag invalid v = invalid .subBag v := by
  simp [subBag, h]

end Value

end Silmaril.Logic.Temporal.TLA.Data.Tagged
