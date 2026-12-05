# TLA+ Bags on tagged values

This slice covers `SetToBag`, bag sum `(+)`, `CopiesIn`, `BagIn`,
`BagToSet`, `EmptyBag` and `BagCardinality` from the pinned standard `Bags`
module. The remaining Bags operators have no checked denotation here.

## Mathematical semantics

A bag is a tagged graph whose outputs are positive integers. Its domain may
be infinite, as in the reference module. `Graph.IsBag` states `IsABag`.
`Graph.copies` is the stored output on the domain and `0` elsewhere, as in
`CopiesIn`. `Graph.count` reads that value as a natural number. The count is
the multiplicity on bags and zero for an absent member of any graph.
[Tagged definitions](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Defs.lean) · [Laws](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Bags/Thms.lean)

| Operator | Denotation and checked laws |
| --- | --- |
| `SetToBag(S)` | `Graph.setToBag s` is `Graph.ofFn s (fun _ => 1)`. It is a bag with domain `s` and counts `1` on members and `0` elsewhere. |
| `B1 (+) B2` | `Graph.bagSum numeric g h` transcribes the pinned body over arbitrary graphs. Its domain is the union of the domains, and `numeric` decides `+` on non-integer outputs. On bags the result is a bag and counts add pointwise. |
| `BagCardinality(B)` | `Graph.bagCardinality` is the total count on a bag with a finite domain and `none` otherwise. `SetToBag` of a finite set has the set's cardinality, `EmptyBag` has `0`, and bag sum adds cardinalities. |
| `Sum` and `DSum` | `Graph.partialCount g s` sums the counts over the members of `s`. On every finite set it satisfies the `DSum` recursion of the pinned `LOCAL Sum` body for any fixed choice policy. Any solution of that recursion over the subsets of a finite domain agrees with it on that domain. |

`Value.bagCardinality invalid` returns a tagged integer exactly when
`Graph.bagCardinality` is defined. Otherwise it returns
`invalid .bagCardinality v` with the original operand, including for
non-functions, outputs that are not positive integers and infinite domains.
The policy is fixed across valuations. The reference leaves the infinite
case unspecified. Pinned TLC raises an error on non-bags, while the Lean
interpretation applies the policy.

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
they reach. The direct interpretation is bound to the resolved
`BagCardinality` declaration ID, `Bags` unit 13. Its body calls the
recursive `LOCAL Sum`, which the collection profile does not lower. The
`partialCount` theorems tie that interpretation to the `DSum` recursion.
Names never select an interpretation. Evaluate with the tagged collection and
Boolean adapters and `Bags.external policy invalid`.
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
cover every expansion of the `SetToBag`, `(+)` and `CopiesIn` bodies whose
operands denote graphs.

- `SetToBag({1, 2}) (+) SetToBag({2})` counts `2` twice, `1` once and the absent `3` zero times, and has `BagCardinality` 3.
- `BagIn` holds for `2` and fails for `3`. `EmptyBag` has cardinality `0` and no copies of `1`.
- `BagCardinality` of `TRUE`, of `[e \in {1} |-> 0]` and of `SetToBag(Nat)` each return the fixed policy on the original operand. `CopiesIn(1, TRUE)` and `SetToBag(TRUE)` reduce to the exact graph and collection policy calls.
- Same-named declarations from another module named `Bags` keep their own bodies. A signature-only `Bags` lacks admission, a caller entry cannot replace the reserved module, and `BagUnion` fails lowering at `LOCAL Sum`.

The module also audits the transitive axioms of these results and the
public laws. The optional Java check builds SANY and TLC from the pinned
archive. SANY accepts both standards, including the trailing text, and the
fixture. TLC, which uses its Java overrides for `(+)`, `CopiesIn`, `BagIn`,
`EmptyBag` and `BagCardinality`, checks the eight in-domain assertions and
rejects `BagCardinality` of a zero multiplicity.
[Source fixture](../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/BagsSource.tla) · [Lean equations and audit](../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Tests.lean) · [Pins and oracle](../../scripts/tla-bags/check.py) · [Fixture license](../../Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures/standard/LICENSE.md)

## Remaining Bags work

`IsABag`, `(-)` and `\sqsubseteq` are written in the admitted collection
syntax, but they have no checked laws or source fixture here. `BagUnion`,
`BagOfAll` and the general `Sum` call the recursive `LOCAL Sum`, and `SubBag`
uses its own recursive `LET` function. Each needs lowering for that recursion
or a direct interpretation with a reference theorem. TLC's error behavior on
non-bags is recorded as a tool difference and is not modeled.
