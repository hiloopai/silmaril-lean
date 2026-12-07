# TLA+ Bags on tagged values

This slice covers `IsABag`, `SetToBag`, bag sum `(+)`, bag difference `(-)`,
`\sqsubseteq`, `CopiesIn`, `BagIn`, `BagToSet`, `EmptyBag`, `BagUnion` and
`BagCardinality` from the pinned standard `Bags` module. `SubBag` and
`BagOfAll` have no checked denotation here.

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
[Tagged definitions](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Defs.lean) · [Laws](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Thms.lean)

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
[Source selector](../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Defs.lean)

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
[Source fixture](../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/BagsSource.tla) · [Lean equations and audit](../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Tests.lean) · [Pins and oracle](../../scripts/tla-bags/check.py) · [Fixture license](../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/standard/LICENSE.md)

## Remaining Bags work

`BagOfAll` and the general `Sum` call the recursive `LOCAL Sum`,
and `SubBag` uses its own recursive `LET` function. `BagOfAll` can reuse
`partialCount_value_unique` with an operator argument, once the primitive
signature admits one. Each needs lowering for that recursion
or a direct interpretation with a reference theorem. TLC's error behavior on
non-bags and the override differences listed under Verification are recorded
and not modeled.
