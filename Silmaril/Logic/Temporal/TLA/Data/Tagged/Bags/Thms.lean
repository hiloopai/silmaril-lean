module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Bags.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Bags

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

end Value

end Silmaril.Logic.Temporal.TLA.Data.Tagged
