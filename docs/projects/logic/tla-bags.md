# TLA+ Bags on tagged values

This slice covers `IsABag`, `SetToBag`, bag sum `(+)`, bag difference `(-)`,
`\sqsubseteq`, `CopiesIn`, `BagIn`, `BagToSet`, `EmptyBag`, `BagUnion` and
`BagCardinality` from the pinned standard `Bags` module, checked
`BagOfAll` calls, also inside larger expressions, and `SubBag`.

## Mathematical semantics

A bag is a tagged graph whose outputs are positive integers. Its domain may
be infinite, as in the reference module. `Graph.IsBag` states `IsABag`, and
`Graph.isBag_iff_mem_functionSet` proves it equivalent to the pinned body
`B \in [DOMAIN B -> {n \in Nat : n > 0}]` for every numeric policy.
`Graph.copies` is the stored output on the domain and `0` elsewhere, as in
`CopiesIn`. `Graph.count` reads that value as a natural number. The count is
the multiplicity on bags and zero for an absent member of any graph. A bag's
domain is exactly its set of keys with a positive count, so bags with equal
counts are equal (`Graph.IsBag.ext`).
[Tagged definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Defs.lean) · [Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Thms.lean)

| Operator | Denotation and checked laws |
| --- | --- |
| `SetToBag(S)` | `Graph.setToBag s` is `Graph.ofFn s (fun _ => 1)`. It is a bag with domain `s` and counts `1` on members and `0` elsewhere. |
| `B1 (+) B2` | `Graph.bagSum numeric g h` transcribes the pinned body over arbitrary graphs. Its domain is the union of the domains, and `numeric` decides `+` on non-integer outputs. On bags the result is a bag and counts add pointwise. |
| `B1 (-) B2` | `Graph.bagDiff numeric g h` transcribes the pinned body over arbitrary graphs. Its domain is the set of keys of `g` whose intermediate value `Graph.diffCopies` is greater than zero, and `numeric` decides `-` and `>` on non-integer values. Only keys of `g` remain, for any graphs. On bags the result is a bag and counts subtract pointwise, truncated at zero. A key remains exactly when `h` has fewer copies of it, a key absent from `h` keeps its count, `(g (+) h) (-) h = g` and `g (-) g = EmptyBag`. |
| `B1 \sqsubseteq B2` | `Graph.Subbag numeric g h` transcribes the pinned body: `DOMAIN g` is contained in `DOMAIN h` and each output of `g` is `\leq` the output of `h` at that key. On bags it holds exactly when every count of `g` is at most the count of `h`. A difference is below its left operand, an operand is below a bag sum, and the relation is antisymmetric on bags. |
| `BagCardinality(B)` | `Graph.bagCardinality` is the total count on a bag with a finite domain and `none` otherwise. `SetToBag` of a finite set has the set's cardinality, `EmptyBag` has `0`, and bag sum adds cardinalities. |
| `Sum` and `DSum` | `Graph.partialCount g s` sums the counts over the members of `s`. On every finite set it satisfies the `DSum` recursion of the pinned `LOCAL Sum` body for any fixed choice policy. Any solution of that recursion over the subsets of a finite domain agrees with it on that domain. `partialCount_value_reference` and `partialCount_value_unique` state the same on tagged values with Naturals `+`, for a graph that stores natural numbers on the set. |
| `BagUnion(S)` | `SetData.bagUnion s` has domain `bagSupport s`, the union of the members' domains, and stores `(copiesFamily s e).partialCount s` at each key, where `copiesFamily s e` is `[B \in S \|-> IF BagIn(e, B) THEN B[e] ELSE 0]`. The guarded domain `IsFiniteBagFamily` is a finite set of bags; a member's domain may be infinite. There the result is a bag, and `bagUnion_reference` and `bagUnion_reference_unique` show that the stored value is exactly the value of the `Sum` recursion, for any `numeric` and choice policy. `count_bagUnion` is the pointwise characterization: the count of `e` is the sum of `g.count e` over the distinct member graphs `g`. A key in no member has count `0` for any family. `BagUnion({}) = EmptyBag`, `BagUnion({B}) = B`, `BagUnion({B, B}) = B`, two distinct bags unite to `B1 (+) B2`, and adding a new bag to a finite family adds it with `(+)`. |

`Value.bagCardinality invalid` returns a tagged integer exactly when
`Graph.bagCardinality` is defined. Otherwise it returns
`invalid .bagCardinality v` with the original operand, including for
non-functions, outputs that are not positive integers and infinite domains.
The policy is fixed across valuations. The reference leaves the infinite
case unspecified.

`Value.bagUnion invalid v` returns `SetData.bagUnion s` exactly when `v` is a
finite set `s` of bags, and `invalid .bagUnion v` otherwise: for non-sets,
sets with a member that is not a bag, and infinite families. For an infinite
family the domain `UNION {BagToSet(B) : B \in S}` is known, but `Sum` over an
infinite domain is the `CHOOSE` of a recursive function equation (book §6.3)
that never reaches `{}`. Every `DSum` that adds a constant to an infinite
set's partial sums solves it, so the value is not determined, and the Lean
interpretation does not assign one. On a finite family whose members are
functions with integer outputs, such as a zero multiplicity, the pinned body
is determined but the operand is outside the bag contract, so it also takes
the policy, as `BagCardinality` does.

The book's Fig. 18.3 writes the `BagUnion` summand as `CopiesIn(e, B)`, which
expands to the pinned `IF BagIn(e, B) THEN B[e] ELSE 0`. Its prose example
`BagUnion({B1, B2, B3}) = B1 (+) B2 (+) B3` holds for distinct bags. Equal
bags are one set member, so `BagUnion({B, B}) = B`.
[Book §18.3 operator table](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=360) · [Fig. 18.3](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=361) Pinned TLC raises an error on non-bags, while the Lean
interpretation applies the policy.

Bag difference subtracts with the pinned Naturals `-`, which the Lean profile
interprets as integer subtraction. This follows the book: [Fig. 18.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=366) defines
Naturals `a - b` as ProtoReals real subtraction, so `B1[e] - B2[e]` is
negative when `B2` has more copies, and the `B[d] > 0` filter removes it. The
pinned `Naturals.tla` is a tool stub whose `-` body is not used. The book's
Fig. 18.3 writes the `(-)` intermediate as `CopiesIn(e, B1) - CopiesIn(e, B2)`.
The pinned body tests `e \in DOMAIN B2` and uses `B1[e]` alone otherwise. The
two agree on bags, and the Lean denotation follows the pinned text.

These denotations are noncomputable and range over arbitrary tagged sets.
An executable enumeration needs a finite representation, an equality test
and its own agreement theorem. Nothing here models TLC's Java value
representation, overflow checks or error behavior.
[*Specifying Systems*, §18.3](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=360) · [Pinned Bags](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Bags.tla) · [Pinned TLC overrides](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/Bags.java)

## Source selection and premises

`Bags.resolve` takes the parsed `Naturals` and `Bags` trees. The caller
attests that they come from the unedited bytes at TLA+ revision
`bc1b506bdcad80bb518bf3776a9161c34ff0fc4c` before assigning the reserved
module identities. The pinned `Bags.tla` ends with a plain-text change log
after its closing line. SANY leaves that text unread, while the native parser
requires complete input. `Bags.moduleUnit` keeps the lines through the first
line starting with `====` and fails if the dropped text names another
module. The Lean test parses the pinned bytes through this projection.

`Checked.lowerState` uses ordinary level-checked collection lowering.
`SetToBag`, `(+)`, `CopiesIn`, `BagIn`, `BagToSet` and `EmptyBag` expand from
their own parsed bodies, with the pinned `Naturals` `+` as the only primitive
they reach. The direct interpretations are bound to the resolved
`BagCardinality` declaration ID, `Bags` unit 13, and `BagUnion`, unit 9.
Their bodies call the recursive `LOCAL Sum`, which the collection profile does
not lower. This is not general recursive elaboration: the `DSum` equation
ranges over `SUBSET DOMAIN f` with a `CHOOSE` element, outside the
predecessor shape of the named-function profile, and FiniteSets supplies
finiteness and `Cardinality` but no value fold. The `partialCount` theorems
tie both interpretations to the `DSum` recursion. For `BagUnion` the test
module also parses a transcription of units 8 and 9 and requires the pinned
parsed units to be structurally equal to it, so a changed `Sum` or
`BagUnion` body fails the gate even if the ID is unchanged.
Names never select an interpretation. Evaluate with the tagged collection and
Boolean adapters and `Bags.external policy invalid`.

`IsABag`, `(-)` and `\sqsubseteq` also expand from their parsed bodies and
get no primitive interpretation. The lowering expands each use of the
`LET B` in `(-)` with fresh witness slots. The `\sqsubseteq` body lowers to a
conjunction of `\subseteq` and a bounded universal quantifier.
[Source selector](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Defs.lean)

## Verification

The pinned inputs are checked in as source fixtures. The script verifies
their SHA-256 pins and builds the Lean test module with `--wfail`.

```sh
python3 -I scripts/tla-bags/check.py
python3 -I scripts/tla-bags/check.py --reference
```

The Lean test module resolves the source fixture and checks the pinned
declaration IDs, slots and LOCAL visibility. It quotes the lowered terms and
proves their values over arbitrary fixed policies and valuations. Shape lemmas
cover every expansion of the `SetToBag`, `(+)`, `(-)`, `\sqsubseteq` and
`CopiesIn` bodies whose operands denote graphs, and every expansion of the
`IsABag` body.

- `SetToBag({1, 2}) (+) SetToBag({2})` counts `2` twice, `1` once and the absent `3` zero times, and has `BagCardinality` 3.
- `BagIn` holds for `2` and fails for `3`. `EmptyBag` has cardinality `0` and no copies of `1`.
- `BagCardinality` of `TRUE`, of `[e \in {1} |-> 0]` and of `SetToBag(Nat)` each return the fixed policy on the original operand. `CopiesIn(1, TRUE)` and `SetToBag(TRUE)` reduce to the exact graph and collection policy calls.
- With `Left == SetToBag({1, 2, 3}) (+) SetToBag({1, 2})` and `Right == SetToBag({1, 3, 4}) (+) SetToBag({3})`, `Diff == Left (-) Right` keeps one copy of `1` (unequal overlap) and both copies of `2` (absent from `Right`). It eliminates `3`, which has more copies on the right, so `~BagIn(3, Diff)`, and has no `4` (absent from `Left`). It is a bag with `BagCardinality` 3 and equals `SetToBag({1, 2}) (+) SetToBag({2})`.
- `Left (-) Left`, `EmptyBag (-) Right` and `[e \in {1} |-> 0] (-) EmptyBag` each equal `EmptyBag`.
- `Diff \sqsubseteq Left`, `EmptyBag \sqsubseteq Right`, `Right \sqsubseteq Right` and `SetToBag({1}) \sqsubseteq SetToBag(Nat)` hold. `Left \sqsubseteq SetToBag({1, 2, 3})` fails by count alone, and `SetToBag({4}) \sqsubseteq Left` by domain alone.
- `IsABag` holds of `Left`, `EmptyBag` and `Diff`, and fails for `[e \in {1} |-> 0]` and `[e \in {1} |-> TRUE]`. `[e \in {1} |-> 0] \sqsubseteq EmptyBag` is `FALSE` by the pinned body, since the domain is not contained. `IsABag(TRUE)` reduces to the exact `DOMAIN` and collection policy calls, and is `FALSE` whenever the numeric policy's `DOMAIN TRUE` is a set.
- With `UnionA == SetToBag({1, 2})` and `UnionB == SetToBag({2, 3}) (+) SetToBag({2})`, `Union == BagUnion({UnionA, UnionB, EmptyBag})` counts `1` once, `2` three times (overlap), `3` once and has no `4` (absent from every member). It has `BagCardinality` 5, is a bag and equals `UnionA (+) UnionB`.
- `BagUnion({UnionA, UnionA}) = UnionA` and differs from `UnionA (+) UnionA`. `BagUnion({}) = EmptyBag`, `BagUnion({EmptyBag}) = EmptyBag` and `BagUnion({UnionB}) = UnionB`.
- `CopiesIn(1, BagUnion({SetToBag(Nat), UnionA})) = 2`: a finite family may contain a bag with an infinite domain.
- `BagUnion(TRUE)`, `BagUnion({[e \in {1} |-> 0], UnionA})`, `BagUnion({TRUE})` and the infinite family `BagUnion({SetToBag({n}) : n \in Nat})` each return the fixed policy on the original operand.
- A fixture-level `Sum(f) == 0` keeps its own body and does not affect `BagUnion`.
- Same-named declarations from another module named `Bags` keep their own bodies, including `IsABag`, `(-)`, `\sqsubseteq` and `BagUnion`. A signature-only `Bags` lacks admission, a caller entry cannot replace the reserved module, and `BagOfAll` fails lowering at `LOCAL Sum`.

The module also audits the transitive axioms of these results and the
public laws. The optional Java check builds SANY and TLC from the pinned
archive. SANY accepts both standards, including the trailing text, and the
fixture. TLC uses its Java overrides for every operator here. It checks the
40 assertions on which the pinned bodies and the overrides agree, including
the zero-multiplicity `(-)` and the two non-bag `IsABag` cases. The script
also checks these tool differences, none of which the Lean interpretation
models:

- TLC rejects `BagCardinality` of a zero multiplicity.
- TLC's `\sqsubseteq` compares only the keys of `B1` with a positive
  difference, so it reports `[e \in {1} |-> 0] \sqsubseteq EmptyBag` as
  `TRUE`.
- TLC returns `FALSE` for `IsABag(TRUE)`, where the Lean interpretation
  applies the fixed policies.
- TLC rejects `TRUE (-) EmptyBag` because its first argument is not a bag.
- TLC's `SetToBag` rejects `Nat`, so TLC cannot check
  `SetToBag({1}) \sqsubseteq SetToBag(Nat)` or
  `CopiesIn(1, BagUnion({SetToBag(Nat), UnionA})) = 2`.
- TLC's `BagUnion` returns the only member of a singleton unchecked, so
  `BagUnion({TRUE})` is `TRUE`.
- TLC adds a zero multiplicity like any count, so
  `BagUnion({[e \in {1} |-> 0], UnionA})` is `UnionA`, as in the pinned body.
- TLC rejects `BagUnion(TRUE)` (not a finite enumerable set) and cannot
  enumerate `{SetToBag({n}) : n \in Nat}`.
[Source fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/BagsSource.tla) · [Lean equations and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Tests.lean) · [Pins and oracle](../../../scripts/tla-bags/check.py) · [Fixture license](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/standard/LICENSE.md)

## `BagOfAll`

The pinned body, the same as Fig. 18.3, is

```tla
BagOfAll(F(_), B) ==
  [e \in {F(d) : d \in BagToSet(B)} |->
     Sum( [d \in BagToSet(B) |-> IF F(d) = e THEN B[d] ELSE 0] ) ]
```

### Mathematical semantics

`Graph.bagOfAll F g` takes the operator argument as a function `F` on values.
Its domain is `g.domain.image F`, and at each key `e` it stores
`(g.fiberCopies F e).partialCount g.domain`, where `Graph.fiberCopies F g e`
is `[d \in BagToSet(B) |-> IF F(d) = e THEN B[d] ELSE 0]`. `F(d) = e` is
value equality, as the tagged `=` decides it.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Defs.lean) · [Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Thms.lean)

- `count_bagOfAll` is the pushforward law, for every graph and every `F`:
  the count of `e` is `∑ᶠ d ∈ F ⁻¹' {e}, g.count d`. A noninjective `F` adds
  the multiplicities it merges. A value that `F` reaches from no key has
  count `0` (`count_bagOfAll_of_not_mem`). `count_bagOfAll_enum` turns the sum
  into a list sum on a domain listed without repetition.
- `count_bagOfAll_of_injOn`: an `F` injective on the domain keeps each
  multiplicity. `IsBag.bagOfAll_id`: `BagOfAll(LAMBDA x : x, B) = B`.
  `bagOfAll_emptyBag`: `BagOfAll(F, EmptyBag) = EmptyBag`.
- `IsBag.bagOfAll`: the result is a bag when each set of keys with one value
  is finite, the condition in the module comment and the book, even if the
  domain is infinite. `IsBag.bagOfAll_of_finite` is the finite-domain case.
- On a bag with a finite domain: `IsBag.bagCardinality_bagOfAll` keeps the
  total multiplicity, `IsBag.bagOfAll_comp` composes two maps, and
  `IsBag.bagOfAll_bagSum` distributes over `(+)`.
- `bagOfAll_reference` and `bagOfAll_reference_unique`: on a bag with a
  finite domain, the stored value at each `e` solves the `DSum` recursion of
  the pinned `Sum` over `fiberCopies`, for any `numeric` and choice policy, and
  every solution gives that value. `partialCount_enum` computes `DSum` on a
  listed set.

The guarded domain is a bag with a finite domain. `Value.bagOfAll F v`
returns the pushed-forward function there and `none` otherwise. It takes no
`BagPolicy`, since the operator argument is not a value the policy could
receive. The module comment and the book say that `BagOfAll(F, B)` defines a
bag iff each set of keys with one value is finite. The pinned body sums over
all of `BagToSet(B)`, and `Sum` over an infinite domain is the `CHOOSE` of a
recursive equation that never reaches `{}`, so the reference value is not
determined there even when every such set is finite. The mathematical laws
above that need only finite fibers state that case. The checked interpretation
gives no value there, as for `BagCardinality`. A finite function with a zero
or non-integer multiplicity is also outside the domain, although the pinned
body is determined for a zero multiplicity.

### Source selection

`BagOfAll` has an operator slot, and the Bags profile's primitive signature
admits only expression arguments, so `Checked.lowerState` still fails at
`LOCAL Sum` on any expression that reaches it. `Bags.BagOfAll.check` admits a
root definition whose result, under ordinary `LET` definitions, is the call
itself:

- The call resolves to the pinned declaration, `Bags` unit 12, with slots
  `[.operator 1, .expression]`. The test module also requires the parsed units
  8 and 12 to be structurally equal to a transcription of `LOCAL Sum` and
  `BagOfAll`, so a changed body fails the gate under the same ID. A
  same-named declaration of the caller or of another module named `Bags`
  fails with `wrongOrigin`.
- The actual is a unary `LAMBDA` or a bare operator name. It is lowered with
  one fresh witness for its parameter, in its own lexical context, so the
  pinned body's bound `d` and `e` capture nothing in it.
- The definition is closed and at most state level. The bag operand is
  lowered as `Checked.lowerState` lowers.

`CheckedCall.eval` evaluates the operand once and returns
`Value.bagOfAll (evalMap ...) (evalBag ...)`. `CheckedCall.eval_of_bag` gives
the pushed-forward graph on a finite bag, and the `Graph.bagOfAll` laws then
apply. `check` does not admit a `BagOfAll` call inside a larger expression,
such as `CopiesIn(1, BagOfAll(F, B))`: that is a call of `CopiesIn`. The
opt-in `compose` below admits it. This is not general recursive elaboration
and not a higher-order primitive signature.
[Checked call](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/BagOfAll/Defs.lean) · [Call laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/BagOfAll/Thms.lean)

### Verification

With `B == [n \in {1, 2, 3} |-> n]`, `d == 0`, `e == 7` and a fixture-level
`Sum(f) == 99`, the test module proves over arbitrary fixed policies and
valuations:

- `BagOfAll(LAMBDA n : n, B) = B`.
- `BagOfAll(LAMBDA n : n = 1, B)` has one `TRUE`, five `FALSE` (two copies of
  `2` and three of `3` merged), no `1`, cardinality 6, and is a bag.
- `BagOfAll(LAMBDA n : n + 10, B)` counts `11`, `12` and `13` once, twice and
  three times, has no `1`, and has cardinality 6.
- `BagOfAll(Tag, B)` with `Tag(n) == <<n, n>>` counts `<<2, 2>>` twice and
  `<<3, 3>>` three times.
- `BagOfAll(LAMBDA n : <<n, d, e>>, B)` counts `<<3, 0, 7>>` three times and
  has no `<<3, 3, 7>>`: the actual's `d` and `e` are the caller's.
- `BagOfAll(LAMBDA n : e, B)` is six copies of `7`. Under
  `LET k == 5`, `BagOfAll(LAMBDA n : k, B)` is six copies of `5`. With
  `VARIABLE x`, `BagOfAll(LAMBDA n : x, B)` is six copies of the value of `x`.
- `BagOfAll(LAMBDA n : n, EmptyBag) = EmptyBag`.
- `BagOfAll(LAMBDA n : n, TRUE)`, `BagOfAll(LAMBDA n : n, [n \in {1} |-> 0])`
  and `BagOfAll(LAMBDA n : n, SetToBag(Nat))` have no value.
- `CopiesIn(1, BagOfAll(LAMBDA n : n, B))` fails with `wrongOrigin` at
  `CopiesIn` and still fails `lowerState` at `LOCAL Sum`. A primed actual fails
  with `notClosedState`, a non-call with `expectedCall`, a decoy `Bags` and a
  caller `BagOfAll` with `wrongOrigin`, and a binary `LAMBDA` does not resolve.

The module audits the transitive axioms of these results and of the laws.
`check.py --reference` runs pinned SANY on the fixture and TLC on 16 assertions
stating the same facts, in a module that extends it. It also checks these
differences, which the Lean interpretation does not model:

- TLC adds a zero multiplicity like any count, as the pinned body does, so
  `BagOfAll(LAMBDA n : n, [n \in {1} |-> 0])` is `[n \in {1} |-> 0]`.
- TLC rejects `BagIn(1, Merge)` over Boolean keys, since it cannot compare an
  integer with a Boolean. The Lean count of `1` is `0`.
- TLC rejects a non-function operand and `SetToBag(Nat)`.
[Source fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/BagOfAllSource.tla) · [Lean equations and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/BagOfAllTests.lean) · [Pins and oracle](../../../scripts/tla-bags/check.py) · [Pinned TLC override](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/Bags.java) · [Book §18.3](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=360)

### Composition

`Bags.BagOfAll.compose checked maxDepth id` is an opt-in selection of a closed
state expression that may contain pinned `BagOfAll` calls anywhere, for
example `CopiesIn(1, BagOfAll(F, B))`, `BagCardinality(BagOfAll(F, B))`,
`BagOfAll(G, BagOfAll(F, B))` and `BagOfAll(F, B) \sqsubseteq C`.
`Checked.lowerState` is unchanged and still fails at `LOCAL Sum`.

- **Selection.** `compose` runs the ordinary level-checked state lowering with
  the Bags profile, so levels, closedness and primes are checked as
  `Checked.lowerState` checks them. The profile adds one call rule through the
  generic `Lowering.operatorCall` hook, whose default keeps the ordinary
  lowering. The rule applies only when the resolved binding is exactly
  `standardId` (`Bags` unit 12) with the slots `[.operator 1, .expression]`.
  A same-named declaration of the caller or of another module named `Bags`
  expands its own body. The operand lowers in the caller's scope. The actual,
  a `LAMBDA`, an operator name or an operator parameter of an enclosing
  definition, is applied to one fresh witness in its own lexical context,
  as in `check`. A named actual must be unary; the resolver already rejects a
  binary actual, directly or through an operator parameter.
- **Holes.** Each call becomes a hole: its operand and actual are stored apart
  from the enclosing expression, which reads the call's value from the hole's
  witness slot. The calls are taken innermost first, so a call in the operand
  or the actual of another call is an earlier hole. An expression actual
  substituted at several places, such as `CopiesIn`'s `B`, is one hole. A hole
  may read only earlier holes. An operand or actual that reads a binder of the
  enclosing expression, such as the `k` of
  `\A k \in S : BagCardinality(BagOfAll(LAMBDA n : n + k, B)) = 6`, or the
  outer parameter in a nested actual, fails with `boundOperand`: such a call
  has no single value.
- **Guarded semantics.** `Composite.eval` evaluates the holes in order with
  `Value.bagOfAll` and then the enclosing expression, or gives `none` as soon
  as one operand is outside the guarded domain, a bag with a finite domain. No
  off-domain call is replaced by a `BagPolicy` value. This guard is strict: a
  call in an `IF` branch that is not taken must still be defined.
- **Selected-branch semantics.** `Composite.evalSelected` evaluates the same
  composite in two steps. First, `assignHoles` tries every hole, in both
  branches, in order. It assigns each hole whose operand and actual read only
  assigned slots and whose operand is in the guarded domain. Any other hole,
  and every later hole that reads it, stays unassigned, without failing.
  This step is not lazy. Second, `selectBranch` evaluates the result's outer
  `IF` chain: it evaluates an `.ite`'s condition, recursively, which must
  give a Boolean, and then only the selected branch. Every other subterm,
  including an `IF` under another operator, has its value only when it reads
  assigned slots alone. So only the condition and the selected branch must
  read assigned holes, and a hole that only an untaken branch reads may be
  outside the guarded domain. The selection is unchanged: every hole, in either branch, is
  still extracted and scope checked, so a bound operand in an untaken branch
  still fails with `boundOperand`. Nothing is rewritten.
- **Agreement and domain.** `Composite.evalSelected_eq_of_eval`: when `eval`
  and `evalSelected` both give a value, it is the same.
  `assignHoles_of_evalHoles` shows that with every hole defined, the same
  slots get the same values, `selectBranch_sound` that every value of
  `selectBranch` is the term's value, and `selectBranch_ite_eval` that an
  `.ite` with a Boolean condition and defined branches has its value. By definition,
  `evalSelected` is `none` when a condition or selected branch reads an
  unassigned hole, or when a condition is not a Boolean. On a non-Boolean
  condition `eval` instead gives the `Booleans` policy value, so
  `evalSelected` can be `none` where `eval` is not. No theorem relates
  `evalSelected` to TLC in general. The pinned reference run checks the
  correspondence only on the fixture: TLC fails on each of the three failure
  cases, an undefined selected branch, an undefined condition and a
  non-Boolean condition, and agrees with the values given.
- **Reference.** TLA+ defines `IF p THEN e1 ELSE e2` as `e1` when `p` is
  `TRUE` and `e2` when `p` is `FALSE`
  ([book §16.1.4, p. 298](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=316)),
  and a `BagOfAll` of a non-bag is a silly expression with an unspecified
  value, not an error
  ([§6.2, p. 67](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=85)).
  So `IF FALSE THEN BagCardinality(BagOfAll(F, TRUE)) ELSE 0` equals `0`
  whatever that value is, which is what `evalSelected` gives. Where it gives
  `none`, the Lean side claims nothing. By source inspection, the pinned TLC
  evaluates the condition, fails on a non-Boolean, and then evaluates only
  the selected branch
  ([`Tool.java`, `OPCODE_ite`](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/tool/impl/Tool.java#L2382-L2393));
  its `Bags.BagOfAll` override fails on an operand outside the guarded domain.
- **Laws.** `Hole.value_of_bag`, `Hole.value_of_not_bag` and
  `Hole.value_of_nonfunction` give a hole's value, `evalHoles_cons_of_value`
  and `evalHoles_cons_of_none` step through the holes, and
  `Composite.eval_of_evalHoles`, `eval_of_evalHoles_none` and `eval_of_nil`
  give the value. `assignHoles_cons_of_value`, `assignHoles_cons_of_none`,
  `selectBranch_ite_ofProp`, `selectBranch_ite_of_not_boolean`,
  `selectBranch_ite_of_none`, `selectBranch_of_wellFormed`, `selectBranch_of_not_wellFormed` and
  `Composite.evalSelected_of_assignHoles` step through `evalSelected`. These
  hold for every accepted expression. The `Graph.bagOfAll` laws then describe
  each hole.
[Composition](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/BagOfAll/Compose/Defs.lean) · [Composition laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/BagOfAll/Compose/Thms.lean) · [Selected-branch proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/DataElab/Bags/BagOfAll/Compose.lean)

With `B == [n \in {1, 2, 3} |-> n]`, `d == 0`, `e == 7`, a fixture-level
`Sum(f) == 99` and `Count(G(_), S) == BagCardinality(BagOfAll(G, S))`, the
test module proves over arbitrary fixed policies and valuations:

- `CopiesIn(FALSE, BagOfAll(LAMBDA n : n = 1, B)) = 5`, and
  `CopiesIn(TRUE, Merge) = 1` through `Merge == BagOfAll(LAMBDA n : n = 1, B)`.
- `BagCardinality(BagOfAll(LAMBDA n : n = 1, B)) = 6`, and
  `Count(LAMBDA n : n + 10, B) = Count(Tag, B) = 6` through an operator parameter.
- `CopiesIn(TRUE, BagOfAll(LAMBDA t : ~t, BagOfAll(LAMBDA n : n = 1, B))) = 5`.
- `CopiesIn(3, BagOfAll(LAMBDA n : CopiesIn(n, BagOfAll(LAMBDA m : m, B)), B)) = 3`.
- `CopiesIn(<<3, 0, 7>>, BagOfAll(LAMBDA n : <<n, d, e>>, B)) = 3`, so the
  caller's `d` and `e` are used, and under `LET k == 5`,
  `CopiesIn(<<2, 5>>, BagOfAll(LAMBDA n : <<n, k>>, B)) = 2`.
- `IF BagCardinality(BagOfAll(LAMBDA n : n, B)) = 6 THEN 1 ELSE 0` is `1`.
- With `VARIABLE x`, `CopiesIn(x, BagOfAll(LAMBDA n : x, B)) = 6`.
- A non-function operand, a zero multiplicity and `SetToBag(Nat)` give
  `none` inside `CopiesIn` and `BagCardinality`, and so does
  `IF FALSE THEN BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) ELSE 0` under
  `eval`.
- Under `evalSelected`, that `IfStrict` is `0`, and
  `IF BagCardinality(BagOfAll(LAMBDA n : n, B)) = 6 THEN CopiesIn(3, BagOfAll(LAMBDA n : n, B)) ELSE BagCardinality(BagOfAll(LAMBDA n : n, TRUE))`
  is `3`, also through `CopiesIn`'s own `IF`, while `eval` gives `none`. The
  nested `IF FALSE THEN BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) ELSE IF TRUE THEN 2 ELSE CopiesIn(1, BagOfAll(LAMBDA n : n, 0))`
  is `2`.
- `evalSelected` gives `none` for a selected branch outside the guarded
  domain, `IF TRUE THEN BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) ELSE 0`,
  for such a condition,
  `IF BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) = 0 THEN 0 ELSE 0`, and for
  `IF 1 THEN 0 ELSE 0`, where `eval` gives a policy value.
- At the root, `Merge`'s composite has the value of `check`'s call.

The meta checks require the parsed units 8 and 12 to equal the transcription,
and a copy of `Bags.tla` with `ELSE 0` changed to `ELSE 1` to fail that gate.
`Checked.lowerState` still fails at `LOCAL Sum` on these expressions and
`check` still rejects `CopiesFalse` with `wrongOrigin`. Without a call,
`compose` gives the `lowerState` term. `\sqsubseteq` in either direction and
`\A k \in {1, 2, 3} : CopiesIn(k, BagOfAll(LAMBDA n : n, B)) = k` compose to one
hole each; their values are checked by TLC only. The bound-variable cases fail
with `boundOperand`, a primed actual with the state-level selection's
`wrongLevel`, and a decoy `Bags` or a caller `BagOfAll` expands its own body
with no hole. `check.py --reference` runs pinned SANY on the fixture and TLC on
19 assertions: the values above, `\sqsubseteq` and the quantifier, the TLC
values of the two `boundOperand` cases, and `IfStrict = 0`, `IfSelected = 3`
and `IfNested = 2`, where TLC skips the untaken branch. TLC rejects the three
operands outside the guarded domain. It also rejects `IfUndefined`,
`IfConditionUndefined` and `IfNonBoolean`, the fixture's three cases where
`evalSelected` gives `none`, each with its expected message.
[Source fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/BagOfAllComposeSource.tla) · [Lean equations and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/BagOfAllComposeTests.lean) · [Pins and oracle](../../../scripts/tla-bags/check.py)

## `SubBag`

The pinned body is not the book's. TLC has no Java override for it and
evaluates it as written:

```tla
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

The book's definition, kept in the module as a comment, is
`{SB \in UNION {[SB -> {n \in Nat : n > 0}] : SB \in SUBSET BagToSet(B)} : \A e \in DOMAIN SB : SB[e] \leq B[e]}`.

### Audit of the pinned body

- `Combine` reads the outer `B[x]`, not `BB[x]`. So `RSB[BB]` depends on `BB`
  only through `DOMAIN BB`: it is the set of bags below `B` whose keys lie in
  `DOMAIN BB`. `BB` serves only as a decreasing measure.
- `<< >>` is the function with an empty domain, so `BB = << >>` holds exactly
  when `DOMAIN BB` is empty (`function_eq_tuple_nil`). `{<< >>}` is
  `{EmptyBag}`.
- `RSB` is a recursive function definition, the `CHOOSE` of a function that
  equals its own body (book §6.3). `RemoveFromDom` shrinks a finite domain by
  one key, so on a finite domain the recursion is well founded and every
  solution agrees on the domain of `RSB`, whichever key the inner
  `CHOOSE x \in DOMAIN BB : TRUE` selects.
- `Biggest` bounds the domain of `RSB`. On a bag with a finite domain it is
  the largest count, or `0` for `EmptyBag`, for any `numeric` and choice
  policy (`biggest_of_bag`, `biggest_eq`). `B` is in the domain of `RSB`
  exactly when its outputs lie in `1..Biggest`. Any bound at least the largest
  count gives the same value at `B`.
- **Guard.** A zero multiplicity puts `B` outside the domain of `RSB`
  (`not_mem_rsbDomain_of_zero`), so `RSB[B]` is an application outside a
  function's domain. On a bag with an infinite domain the recursion never
  reaches `<< >>`. Both `BB |-> subbags with keys in DOMAIN BB` and
  `BB |-> such subbags with a finite domain` solve it, and they differ at `B`
  (`subBag_reference_not_unique`), even for `SetToBag(Nat)`, where `Biggest`
  is `1`. The book's set is defined there, but the pinned body does not
  determine it. So the checked domain is a bag with a finite domain.

### Mathematical semantics

`Graph.subBagsOn g t` is the set of bags `h` with `DOMAIN h ⊆ t` and
`h.count x ≤ g.count x` at every `x`, and `Graph.subBags g` is
`g.subBagsOn g.domain`, the book's set.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Defs.lean) · [Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Thms.lean) · [Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/Data/Tagged/SubBag.lean)

- `mem_subBags`, for every graph: a value is a member exactly when it is a bag
  whose counts are bounded by `B`'s. A key absent from `B` has count `0`, so no
  member has it. `mem_subBags_iff_subbag`: on a bag this is `SB \sqsubseteq B`
  by the pinned `\sqsubseteq` body, for every `numeric`. A zero multiplicity
  satisfies that body but is not a member, since it is not a bag.
  `emptyBag_mem_subBags` and `IsBag.self_mem_subBags`.
- `subBagsOn_empty`: the subbags without keys are `{<< >>}`.
  `subBagsOn_remove`: for any key `x` of `t` and any graph,
  `subBagsOn g t = Combine(x, subBagsOn g (t \ {x}))`.
- `subBagList g xs` enumerates the subbags with keys in `xs` in the shape of
  `Combine`: those without the head key, then each of them with
  `1..count` copies of it. `mem_subBagList` is the membership law,
  `subBagsOn_enum` equates the set with the list, `nodup_subBagList` holds for
  keys without repetition, and `length_subBagList` is
  `∏ (count + 1)`.
- `cardinality_subBags`: a graph with a finite domain has
  `∏ᶠ x ∈ DOMAIN B, (count x + 1)` subbags. `cardinality_subBagsOn_enum` is
  the list form.

### Reference recursion

`Graph.combine`, `Graph.removeFromDom`, `Graph.extendAt`, `Graph.biggest` and
`Graph.rsbDomain biggest` transcribe the `LET` definitions, with `1..B[x]` as
the integers `1..count x` (`B[x]` is that integer on a bag). The comprehension
in `Combine` ranges over the function members of `BagSet`. Every `RSB` value of
a solution is a set of functions, so other members never arise.
`Graph.SolvesSubBagRecursion g choice biggest rsb` states the `RSB` equation at
every `BB` of the domain, with `x` chosen by `choice`.

- `subBag_reference`: `BB |-> subBagsOn g (DOMAIN BB)` solves it for every
  graph, choice policy and bound.
- `subBag_reference_unique_at`: on a finite domain every solution, for any
  choice policy, equals `subBagsOn g (DOMAIN BB)` at each `BB` in the domain of
  `RSB`. `subBag_reference_unique`: on a bag with a finite domain and any bound
  at least its largest count, such as `Biggest`, every solution has the value
  `SubBag(B)` at `B`. The proof is by induction on the size of `DOMAIN BB`; no
  enumeration order is chosen.
- `subBag_reference_not_unique`: the infinite case above.

`Value.subBag invalid v` returns the set `Graph.subBags g` when `v` is a bag
with a finite domain, and `invalid .subBag v` otherwise: for non-functions,
zero or non-integer multiplicities and infinite domains.

### Source selection

`SubBag` has one expression slot, so unlike `BagOfAll` it is bound as a
primitive of the Bags profile, at its resolved declaration, `Bags` unit 11
(`subBagId`). `Checked.lowerState` lowers `SubBag(B)` anywhere in a closed
state expression, such as `X \in SubBag(B)`, to that primitive and does not
expand the body. This is not general recursive elaboration: the `RSB`
equation ranges over a set of functions with a `CHOOSE` element, outside the
named-function profile. The test module requires the parsed unit 11 to be
structurally equal to a transcription of the body above, which
`SolvesSubBagRecursion` and the definitions state, and checks that two
one-token mutations of the transcription (`0..B[x]` for `1..B[x]`, and `{}` for
`{<< >>}`) fail that comparison.
[Source selector](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Defs.lean)

### Verification

With `B == [n \in {1, 2, 3} |-> n]`, and caller definitions named `x`, `BB`,
`RSB`, `Combine`, `Biggest` and `RemoveFromDom`, the test module proves over
arbitrary fixed policies and valuations:

- `SubBag(B)` is `Graph.subBags` of `B`, its members are the bags with counts
  bounded by `1`, `2` and `3`, and it has `2 * 3 * 4 = 24` members.
- `SubBag(EmptyBag) = {EmptyBag}`. `SubBag([n \in {5} |-> 2])` has three
  members: `EmptyBag` and one and two copies of `5`, but not three.
- `EmptyBag`, `B` and `[n \in {2, 3} |-> 2]` are members of `SubBag(B)`.
  `[n \in {2} |-> 3]` (count above `B`'s), `[n \in {4} |-> 1]` (key absent
  from `B`) and `[n \in {1} |-> 0]` (not a bag) are not.
- `SubBag(TRUE)`, `SubBag([n \in {1} |-> 0])`, `SubBag([n \in {1} |-> TRUE])`
  and `SubBag(SetToBag(Nat))` each return the fixed policy on the original
  operand.
- On `B`, `Biggest` is `3` for any `numeric` and choice policy, and every
  solution of the `RSB` equation has the value `SubBag(B)` at `B`.
- Every use lowers to `subBagId`, and no use reaches the caller's
  same-named definitions. A `SubBag` of another module named `Bags` and a
  caller-defined `SubBag` keep their own bodies, and a signature-only `Bags`
  supplies no admitted `SubBag`.

The module audits the transitive axioms of these results and of the laws.
`check.py --reference` runs pinned SANY on the fixture and TLC on 11
assertions stating the same facts, including `Cardinality(SubBag(B)) = 24`
and equality with the book's set bounded by `Biggest`. TLC evaluates the
pinned recursion here. It also checks four differences, which the Lean
interpretation does not model: TLC stops at `DOMAIN TRUE`, at `RSB[B]` for a
zero multiplicity (the domain of `RSB` is `{<< >>}`), at its `SetToBag`
override on `Nat`, and at `r \geq s` on Boolean multiplicities.
[Source fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/SubBagSource.tla) · [Lean equations and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/SubBagTests.lean) · [Pins and oracle](../../../scripts/tla-bags/check.py) · [Book §18.3](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=360)

## Remaining Bags work

`compose` admits a `BagOfAll` call inside a larger expression only when the
call is closed: a call whose operand or actual reads a bound variable of the
enclosing expression would need a primitive signature with operator
arguments. `evalSelected` selects branches only along the result's outer `IF`
chain, and `CASE`, the short-circuit `/\` and `\/`, and an `IF` under another
operator stay strict. `SubBag` of a bag with an infinite domain has no value from the
pinned body. TLC's error behavior on non-bags and the override differences
listed under Verification are recorded and not modeled.
