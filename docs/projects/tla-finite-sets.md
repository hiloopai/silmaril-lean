# TLA+ FiniteSets on tagged values

`SetData.elements` views the members of a tagged set extensionally.
`SetData.Finite` holds exactly when some finite list enumerates those members.
`SetData.cardinality` returns a natural count on finite sets and `none` on
infinite sets. Empty cardinality is zero. Enumeration cardinality is the
cardinality of the list's `toFinset` under classical value equality, so repeats
count once. Finiteness is closed under subsets, unions and differences.
[Tagged definitions](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/FiniteSets/Defs.lean) · [Laws](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/FiniteSets/Thms.lean)

The covering theorem uses the same domain as Figure 18.2. A sequence is in
`Seq(S)`, and every member of `S` occurs at an index in `1..Len(seq)`.
The cardinality equations give zero on empty and one plus the count after
removing any member from a nonempty finite set. This covers the reference
`CHOOSE` because every admissible choice removes exactly one member. All
subsets of a finite set are finite, as required by the domain of the reference
function `CS`.
[*Specifying Systems*, §§6.1 and 18.2](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=358)

`Value.isFiniteSet` returns a tagged Boolean on every tagged set, including
FALSE for infinite sets. `Value.cardinality` returns a tagged integer on
finite sets. Both use the fixed `FiniteSetPolicy` on values without a set tag,
and cardinality also uses it on infinite sets. The policy receives the
operation and original operand. These denotations are noncomputable on the
arbitrary tagged carrier. An executable consumer would need a finite
enumeration and an equality test for its representation. The Lean count
imposes no executable bounds or Java error behavior.
[Tagged operator definitions](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/FiniteSets/Defs.lean) · [Pinned TLC implementation](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/FiniteSets.java)

## Source selection and premises

`FiniteSets.resolve` takes all three parsed standard trees. The caller attests
that they come from the unedited bytes at TLA+ revision
`bc1b506bdcad80bb518bf3776a9161c34ff0fc4c` before assigning the reserved module
identities. `Checked.lowerState` uses ordinary level-checked collection
lowering and binds the mathematical interpretations to the resolved
`FiniteSets` units 2 and 3. Both LOCAL INSTANCE declarations are resolved.
The direct interpretations supply the domain policy and the finite recursion
equation. Other parsed source operators expand normally. The numeric entries
reuse the pinned source IDs in `Sequences.parsedNumericAt`, including
`Naturals` unit 0 for `Nat`. Unadmitted numeric tool stubs fail lowering.
Evaluate with the tagged collection and Boolean adapters and
`FiniteSets.external policy invalid`, fixing the policies across valuations.
[Source selector](../../Silmaril/Logic/Temporal/TLA/DataElab/FiniteSets/Defs.lean) · [Pinned FiniteSets](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/FiniteSets.tla) · [Pinned Naturals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla)

## Verification and follow-ups

`make check` compiles the standard Lean test module when its dependencies are
in scope. The pinned TLA+ inputs are checked in as unedited source fixtures.
The standalone script verifies their SHA-256 pins before building the test
module.
[Fixture license](../../Silmaril/Logic/Temporal/TLA/DataElab/FiniteSets/Fixtures/standard/LICENSE.md)

```sh
python3 -I scripts/tla-finite-sets/check.py
python3 -I scripts/tla-finite-sets/check.py --reference
```

The Lean test module resolves the source fixtures and quotes the actual
lowered terms for equations over arbitrary fixed policies and valuations.
It audits their transitive axioms and those of the public laws. Same-named foreign source definitions keep their own meanings,
a foreign signature lacks admission, and ill-typed and infinite operands
exercise the exact policy calls. The optional Java check builds from the
pinned archive, runs SANY on the original standards and fixture, and runs TLC
on the four in-domain assertions.
[Source fixture](../../Silmaril/Logic/Temporal/TLA/DataElab/FiniteSets/Fixtures/FiniteSetsSource.tla) · [Lean equations and audit](../../Silmaril/Logic/Temporal/TLA/DataElab/FiniteSets/Tests.lean) · [Pins and oracle](../../scripts/tla-finite-sets/check.py)

Bags can reuse finiteness and cardinality for the support of a
positive-multiplicity graph. Bag cardinality still needs a sum of
multiplicities. The mathematical helpers from TLC, including `@@`, remain
separate source admissions and proof goals.
