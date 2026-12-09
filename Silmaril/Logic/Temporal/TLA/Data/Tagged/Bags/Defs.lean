module

public import Mathlib.Algebra.BigOperators.Finprod
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Defs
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

/-! ### `BagOfAll`

The pinned body is
`[e \in {F(d) : d \in BagToSet(B)} |-> Sum([d \in BagToSet(B) |-> IF F(d) = e THEN B[d] ELSE 0])]`.
`F` is an operator argument, so the mathematical denotation takes it as a
function on values. `Sum` ranges over all of `BagToSet(B)`, so its value is
fixed exactly when the bag's domain is finite, even when every fiber of `F`
is finite. -/

namespace Graph

/-- `[d \in BagToSet(B) |-> IF F(d) = e THEN B[d] ELSE 0]`, the argument of
`Sum` at the key `e` in the pinned `BagOfAll` body. -/
noncomputable def fiberCopies (F : Value.{u} → Value.{u}) (g : Graph.{u}) (e : Value.{u}) : Graph.{u} :=
  open Classical in
  ofFn g.domain fun d => if F d = e then g.copies d else .integer 0

/-- `BagOfAll(F, B)` on a graph: each value `F(d)` of a key counts the copies
summed over the keys with that value, `(g.fiberCopies F e).partialCount g.domain`.
The value is the reference one on a bag with a finite domain, where
`bagOfAll_reference` ties it to the `Sum` recursion. -/
noncomputable def bagOfAll (F : Value.{u} → Value.{u}) (g : Graph.{u}) : Graph.{u} :=
  ofFn (g.domain.image F) fun e => .integer ((g.fiberCopies F e).partialCount g.domain)

end Graph

/-! ### `SubBag`

The pinned body is the one TLC evaluates (TLC has no override for it):

```
SubBag(B) ==
  LET RemoveFromDom(x, f) == [y \in (DOMAIN f) \ {x} |-> f[y]]
      Combine(x, BagSet) ==
         BagSet \cup
          {[y \in (DOMAIN f) \cup {x} |-> IF y = x THEN i ELSE f[y]] :
                f \in BagSet, i \in 1..B[x]}
      Biggest == LET Range == {B[x] : x \in DOMAIN B}
                 IN  IF Range = {} THEN 0
                                   ELSE CHOOSE r \in Range :
                                           \A s \in Range : r \geq s
      RSB[BB \in UNION {[S -> 1..Biggest] : S \in SUBSET DOMAIN B}] ==
        IF BB = << >> THEN {<< >>}
                      ELSE LET x == CHOOSE x \in DOMAIN BB : TRUE
                           IN  Combine(x, RSB[RemoveFromDom(x, BB)])
  IN RSB[B]
```

`Combine` reads the outer `B[x]`, so `RSB[BB]` depends on `BB` only through
its domain. The book's definition, kept in the module as a comment, is the set
of bags `SB` with `BagToSet(SB) \subseteq BagToSet(B)` and `SB[e] \leq B[e]`.
`Graph.subBags` states that set for every graph. -/

namespace Graph

/-- The bags below `g` whose keys lie in `t`: bags `h` with `DOMAIN h ⊆ t` and
`h.count x ≤ g.count x` at every `x`. The carrier
`UNION {[S -> Nat] : S \in SUBSET t}` only bounds the separation. -/
noncomputable def subBagsOn (g : Graph.{u}) (t : SetData.{u}) : SetData.{u} :=
  ((t.powerset.image fun s => .set ((s.asSet.getD .empty).functionSet .naturals)).sUnion).sep
    fun v => ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ h.domain.subset t ∧ ∀ x, h.count x ≤ g.count x

/-- The set of all subbags of `g`, the book's `SubBag(B)`: the bags whose
counts are bounded by `g`'s. `mem_subBags` holds for every graph. -/
noncomputable def subBags (g : Graph.{u}) : SetData.{u} := g.subBagsOn g.domain

/-- `RemoveFromDom(x, f) == [y \in (DOMAIN f) \ {x} |-> f[y]]`. -/
noncomputable def removeFromDom (x : Value.{u}) (f : Graph.{u}) : Graph.{u} :=
  ofFn (f.domain.diff (SetData.enum [x])) f.copies

/-- `[y \in (DOMAIN f) \cup {x} |-> IF y = x THEN i ELSE f[y]]`, the element of
`Combine` for one `f` and one `i`. -/
noncomputable def extendAt (x i : Value.{u}) (f : Graph.{u}) : Graph.{u} :=
  open Classical in
  ofFn (f.domain.union (SetData.enum [x])) fun y => if y = x then i else f.copies y

/-- `Combine(x, BagSet)` for the outer bag `g`:
`BagSet \cup {extendAt x i f : f \in BagSet, i \in 1..B[x]}`. On a bag,
`B[x]` is the integer `g.count x`. The comprehension ranges over the function
members of `BagSet`; every `RSB` value in a solution of the recursion is a set
of functions (`subBag_reference_unique_at`), so other members never arise. -/
noncomputable def combine (g : Graph.{u}) (x : Value.{u}) (bagSet : SetData.{u}) : SetData.{u} :=
  bagSet.union (((bagSet.sep fun f => f.asFunction.isSome).image fun f =>
    .set ((SetData.intRange 1 (g.count x)).image fun i =>
      .function (extendAt x i ((f.asFunction).getD (setToBag .empty))))).sUnion)

/-- `UNION {[S -> 1..biggest] : S \in SUBSET DOMAIN B}`, the domain of `RSB`. -/
noncomputable def rsbDomain (g : Graph.{u}) (biggest : Int) : SetData.{u} :=
  (g.domain.powerset.image fun s => .set ((s.asSet.getD .empty).functionSet (SetData.intRange 1 biggest))).sUnion

/-- `Biggest`: `0` when `Range == {B[x] : x \in DOMAIN B}` is empty, and
otherwise `CHOOSE r \in Range : \A s \in Range : r \geq s`, with `r \geq s`
read as `s \leq r`. `numeric` decides `\leq` on non-integer outputs. -/
noncomputable def biggest (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (g : Graph.{u}) : Value.{u} :=
  open Classical in
  if g.domain.image g.copies = SetData.empty then .integer 0
  else choice.choose fun r => (g.domain.image g.copies).mem r ∧
    ∀ s, (g.domain.image g.copies).mem s → (Value.le numeric s r).isTrue

/-- `rsb` solves the pinned `RSB` equation at every `BB` in
`UNION {[S -> 1..biggest] : S \in SUBSET DOMAIN B}`, with
`x == CHOOSE x \in DOMAIN BB : TRUE` taken from `choice`. A recursive function
definition denotes `CHOOSE RSB : RSB = [BB \in D |-> ...]`, so its value at `B`
is determined exactly when every solution agrees there. -/
def SolvesSubBagRecursion (g : Graph.{u}) (choice : Data.ChoicePolicy Value.{u}) (biggest : Int)
    (rsb : Graph.{u} → SetData.{u}) : Prop :=
  open Classical in
  ∀ bb : Graph.{u}, (g.rsbDomain biggest).mem (.function bb) →
    rsb bb = if Value.function bb = Value.tuple [] then SetData.enum [Value.tuple []]
      else g.combine (choice.choose bb.domain.mem) (rsb (removeFromDom (choice.choose bb.domain.mem) bb))

/-- A count-bounded enumeration of the subbags of `g` with keys in a list, in
the shape of `Combine`: the subbags without the head key, then each of them
extended by `1..g.count x` copies of it. -/
noncomputable def subBagList (g : Graph.{u}) : List Value.{u} → List Graph.{u}
  | [] => [setToBag .empty]
  | x :: xs =>
    let rest := g.subBagList xs
    rest ++ rest.flatMap fun f =>
      (List.range (g.count x)).map fun (i : Nat) => extendAt x (.integer ((i : Int) + 1)) f

end Graph

/-- `BagOfAll(F, B)` on its guarded domain, a bag with a finite domain, and
`none` otherwise. The operator argument `F` is not a value, so no fixed value
policy is applied outside the domain: a checked source call reports `none`. -/
noncomputable def Value.bagOfAll (F : Value.{u} → Value.{u}) (v : Value.{u}) : Option Value.{u} :=
  open Classical in
  match v.asFunction with
  | some g => if g.IsBag ∧ g.domain.Finite then some (function (g.bagOfAll F)) else none
  | none => none

inductive BagOp where
  | bagCardinality | bagUnion | subBag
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

/-- `SubBag(B)` on its guarded domain, a bag with a finite domain, and the
fixed policy on the original operand otherwise. On an infinite bag the pinned
`RSB` recursion never reaches `<< >>` and has several solutions
(`subBag_reference_not_unique`), and on a function with a zero multiplicity
`B` is outside the domain of `RSB`. -/
noncomputable def Value.subBag (invalid : BagPolicy.{u}) (v : Value.{u}) : Value.{u} :=
  open Classical in
  match v.asFunction with
  | some g => if g.IsBag ∧ g.domain.Finite then set g.subBags else invalid .subBag v
  | none => invalid .subBag v

end Silmaril.Logic.Temporal.TLA.Data.Tagged
