module

public import Mathlib.Algebra.BigOperators.Finprod
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Defs

/-! Mathematical bags on tagged function graphs, after the pinned `Bags` module.

A bag is a graph whose outputs are positive integers. These denotations are
noncomputable and range over arbitrary, possibly infinite, domains. An
executable enumeration is a separate representation with its own agreement
theorem. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

/-- `{n \in Nat : n > 0}` in the pinned `IsABag` body. `numeric` decides `>`
on non-integer values, which are not in `Nat`. -/
noncomputable def SetData.positiveCounts (numeric : Unspecified.{u}) : SetData.{u} :=
  SetData.naturals.sep fun n => (Value.lt numeric (.integer 0) n).isTrue

namespace Graph

/-- `IsABag(B)`: every output is a positive integer. The domain may be infinite.
`isBag_iff_mem_functionSet` ties it to the pinned body. -/
def IsBag (g : Graph.{u}) : Prop :=
  ∀ x y, g.relates x y → ∃ n : Nat, 0 < n ∧ y = Value.integer n

/-- `CopiesIn(e, B)` on a graph: the stored output on the domain and `0` elsewhere. -/
noncomputable def copies (g : Graph.{u}) (x : Value.{u}) : Value.{u} :=
  (g.lookup x).getD (.integer 0)

/-- The natural number of copies. It is the multiplicity on bags and zero off the domain. -/
noncomputable def count (g : Graph.{u}) (x : Value.{u}) : Nat :=
  ((g.copies x).asInt.getD 0).toNat

/-- `SetToBag(S) == [e \in S |-> 1]`. -/
noncomputable def setToBag (s : SetData.{u}) : Graph.{u} :=
  ofFn s (fun _ => .integer 1)

/-- `B1 (+) B2` from the pinned body. `numeric` decides `+` on non-integer outputs,
so the equation is the reference one on arbitrary graphs. -/
noncomputable def bagSum (numeric : Unspecified.{u}) (g h : Graph.{u}) : Graph.{u} :=
  ofFn (g.domain.union h.domain) (fun x => Value.add numeric (g.copies x) (h.copies x))

/-- The intermediate bag `B` of the pinned `B1 (-) B2` body at a key of `DOMAIN B1`.
Naturals `-` is integer subtraction, as the book's Naturals takes it from real
subtraction, so a larger count in `B2` gives a negative value. `numeric`
decides `-` on non-integer outputs. -/
noncomputable def diffCopies (numeric : Unspecified.{u}) (g h : Graph.{u}) (x : Value.{u}) : Value.{u} :=
  open Classical in
  if h.domain.mem x then Value.sub numeric (g.copies x) (h.copies x) else g.copies x

/-- `B1 (-) B2` from the pinned body: the keys of `DOMAIN B1` whose intermediate
value is greater than zero, with that value. `numeric` decides `>` on
non-integer values. -/
noncomputable def bagDiff (numeric : Unspecified.{u}) (g h : Graph.{u}) : Graph.{u} :=
  ofFn (g.domain.sep fun x => (Value.lt numeric (.integer 0) (diffCopies numeric g h x)).isTrue)
    (diffCopies numeric g h)

/-- `B1 \sqsubseteq B2` from the pinned body on arbitrary graphs. `numeric`
decides `\leq` on non-integer outputs. -/
def Subbag (numeric : Unspecified.{u}) (g h : Graph.{u}) : Prop :=
  g.domain.subset h.domain ∧
    ∀ x, g.domain.mem x → (Value.le numeric (g.copies x) (h.copies x)).isTrue

/-- `DSum[S]` in the pinned `Sum` body: the total count over the members of `S`. -/
noncomputable def partialCount (g : Graph.{u}) (s : SetData.{u}) : Nat :=
  ∑ᶠ x ∈ s.elements, g.count x

/-- Total multiplicity, defined exactly on bags with a finite domain. -/
noncomputable def bagCardinality (g : Graph.{u}) : Option Nat :=
  open Classical in
  if g.IsBag ∧ g.domain.Finite then some (g.partialCount g.domain) else none

end Graph

/-! ### `BagUnion`

The pinned body is
`[e \in UNION {BagToSet(B) : B \in S} |-> Sum([B \in S |-> IF BagIn(e, B) THEN B[e] ELSE 0])]`.
`Sum(f)` is `DSum[DOMAIN f]` for the recursive function
`DSum[T \in SUBSET DOMAIN f] == IF T = {} THEN 0 ELSE f[elt] + DSum[T \ {elt}]`
with `elt == CHOOSE e \in T : TRUE`. Its value is fixed exactly when the
family `S` is finite. -/

namespace SetData

/-- The guarded domain of `BagUnion`: a finite set whose members are all bags.
Bags in the family may have infinite domains. -/
def IsFiniteBagFamily (s : SetData.{u}) : Prop :=
  s.Finite ∧ ∀ b, s.mem b → ∃ g : Graph.{u}, b = .function g ∧ g.IsBag

/-- `IF BagIn(e, B) THEN B[e] ELSE 0` for a family member `B`: `CopiesIn` on a
function. Non-functions are outside the guarded domain and read as `0` here. -/
noncomputable def memberCopies (b x : Value.{u}) : Value.{u} :=
  match b.asFunction with
  | some g => g.copies x
  | none => .integer 0

/-- `[B \in S |-> IF BagIn(e, B) THEN B[e] ELSE 0]`, the argument of `Sum` in
the pinned `BagUnion` body. Its domain is the family itself, so equal members
are one key. -/
noncomputable def copiesFamily (s : SetData.{u}) (x : Value.{u}) : Graph.{u} :=
  Graph.ofFn s fun b => memberCopies b x

/-- `UNION {BagToSet(B) : B \in S}` for a family of functions. Non-functions
are outside the guarded domain and contribute no keys here. -/
noncomputable def bagSupport (s : SetData.{u}) : SetData.{u} :=
  (s.image fun b => .set ((b.asFunction.map Graph.domain).getD empty)).sUnion

/-- `BagUnion(S)` on a family: each key of a member counts the copies summed
over the distinct members, `(copiesFamily s x).partialCount s`. The value is
the reference one on `IsFiniteBagFamily`, where `bagUnion_reference` ties it
to the `Sum` recursion. -/
noncomputable def bagUnion (s : SetData.{u}) : Graph.{u} :=
  Graph.ofFn s.bagSupport fun x => .integer ((s.copiesFamily x).partialCount s)

end SetData

inductive BagOp where
  | bagCardinality | bagUnion
  deriving DecidableEq, Repr

/-- Fix one policy across valuations. `BagCardinality` uses it on non-functions,
non-bags and bags with an infinite domain. `BagUnion` uses it on non-sets,
infinite sets and sets with a member that is not a bag. -/
abbrev BagPolicy := BagOp → Value.{u} → Value.{u}

noncomputable def Value.bagCardinality (invalid : BagPolicy.{u}) (v : Value.{u}) : Value.{u} :=
  match v.asFunction.bind Graph.bagCardinality with
  | some n => integer (Int.ofNat n)
  | none => invalid .bagCardinality v

/-- `BagUnion(S)` on its guarded domain, a finite set of bags, and the fixed
policy on the original operand otherwise. The reference leaves an infinite
family unspecified even when the union of domains is known. -/
noncomputable def Value.bagUnion (invalid : BagPolicy.{u}) (v : Value.{u}) : Value.{u} :=
  open Classical in
  match v.asSet with
  | some s => if s.IsFiniteBagFamily then function s.bagUnion else invalid .bagUnion v
  | none => invalid .bagUnion v

end Silmaril.Logic.Temporal.TLA.Data.Tagged
