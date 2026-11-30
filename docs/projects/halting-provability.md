# Halting sentences and proof certificates

`Silmaril.Logic.Halting` uses a type of problems to keep the program and its input typed. A
`Computation` supplies a type of finite witnesses for each problem and an acceptance predicate.
`Computation.Halts` asserts existence of an accepted witness. The halting room interprets
`Sentence.halts` and `Sentence.nonhalts` as existence and its negation in each model's witness
domain. A machine adapter determines which interpretation is operational. Failure at one fuel
bound leaves unbounded halting open. Problem maps send sentences forward and restrict the
witness family and acceptance predicate in the reverse direction. [Definitions](../../Silmaril/Logic/Halting/Defs.lean) · [Satisfaction lemmas](../../Silmaril/Logic/Halting/Thms.lean)

`Theory.Provable` asserts existence of a proof of the translated object-language sentence.
`Theory.RepresentsWitnesses` specifies a proof-producing map for accepted finite runs.
Reflection from proofs to operational truth uses three separate facts. The calculus is sound
for its axioms, its designated model satisfies those axioms, and both translated sentences have
the intended meaning in that model. Together with the witness map, these facts give
`Theory.provable_halts_iff` for the positive sentence. A theorem of negative halting implies
operational nonhalting under the soundness premises. The interface supplies no converse for
negative halting. [Theory definitions](../../Silmaril/Logic/Halting/Theory/Defs.lean) · [Theory lemmas](../../Silmaril/Logic/Halting/Theory/Thms.lean)

`Theory.Connectives` adds target conjunction and disjunction with satisfaction laws and proof
introductions. For positive translations, `provable_haltsAnd_iff` and `provable_haltsOr_iff`
characterize the compound theoremhood by the corresponding operational conjunction or
disjunction under the same soundness and witness hypotheses. The disjunctive reflection returns
truth of a branch in the designated computation. An independently encoded machine composition
would need its own connection to these target formulas. [Connective theorems](../../Silmaril/Logic/Halting/Theory/Connectives/Thms.lean)

### Encoded conjunction and disjunction

The encoding of a combined computation has its own translated sentence. Each bridge direction
is a map of target derivations. An internal implication theorem gives such a map by modus
ponens. The outward AND bridge and conjunction elimination give proofs of both branches. Two
branch proofs, conjunction introduction, and the inward bridge give a proof of encoded AND.
Either branch proof gives encoded OR using disjunction introduction and the inward bridge.
[Bridge definitions](../../Silmaril/Logic/Halting/Theory/Connectives/Encoding/Defs.lean)

The outward OR bridge and soundness at a representing model give operational halting of some
branch. Reflection to a proved branch requires the local disjunction property at the translated
pair. With both bridge directions, this property is equivalent to reflection for the encoded OR.
Classical logic proves `a ∨ ¬a`. The two valuations of a free atom refute theoremhood of the
individual branches. For positive halting translations,
finite-witness proof production for the two branches can establish the local property by
turning the operational branch truth into a proof. [Bridge theorems](../../Silmaril/Logic/Halting/Theory/Connectives/Encoding/Thms.lean)

## Hets-associated institutions

Each supported adapter targets the registered Lean institution at the indicated signature. A
propositional fact leaf retains the actual accepted witness. Natural deduction combines these
facts, and room corridors transport the proof certificates into the image fragment of the target
syntax. Each adapter supplies a soundness theorem, a designated model satisfying the translated
axioms, and a proof-producing witness map. [Adapters](../../Silmaril/Logic/Halting/Hets/Thms.lean) · [Lean node registrations](../../Silmaril/LogicGraph/Nodes/Logic/Defs.lean)

| Pinned Hets name | Registered Lean institution | Supported fragment |
| --- | --- | --- |
| Propositional | `Examples.PL.inst` | One atom per problem and its negation, with propositional natural deduction over witness facts. |
| CASL | `Examples.FOL.inst` | Many-sorted FOL at the nullary relation signature from `PLtoFOL`. |
| CASL | `Examples.UFOL.inst` | The unsorted FOL relative, with a nonempty carrier and nullary relations. |
| CommonLogic | `CommonLogic.Core.inst` | The existing many-sorted encoding of the nullary FOL fragment. The absence of operations makes its operation-typing condition vacuous. |
| Modal | `Modal.inst` | The propositional fragment at the designated world of a pointed model. |

The CASL equational registration `Examples.EQ.inst` has equations as sentences and lacks a
negation connective. It has no certified two-polarity adapter here. Full CASL, general Common
Logic and Modal proof calculi, and native Hets prover certificates are outside this profile.
Every other name in the pinned Hets inventory lacks a checked halting sentence and certificate
adapter here. The pinned inventory alone supplies names and edge metadata. [Pinned Hets inventory](../../silmaril/logic-graph/hets.toml)

## ZFC proof search

The beaver scans the natural-number codes in order, looking for a derivation of bottom in the
repository's scoped ZFC calculus. `ProofCoding` takes a decoder into genuine closed derivation
trees and requires coverage of every such tree. `halts_iff_inconsistent` proves that some finite
fuel succeeds exactly when bottom is derivable. This is an external theorem about the scan and
ZFC derivations. [Search and coding](../../Silmaril/Logic/Halting/ZFC/Defs.lean) · [Scoped ZFC](../../Silmaril/Logic/SetTheory/Inductive/ZFC.lean)

`Arithmetization.internalEquivalence` constructs a ZFC derivation of the equivalence between the
closed search sentence and the existential proof predicate for bottom. Its hypotheses are open
formulas and local ZFC proof rules for scan coverage and both directions of checker correctness.
The proof uses existential introduction and elimination on the candidate code. For the negative
sentence, a ZFC derivation of nonhalting would yield a derivation of the internal consistency
sentence. The applicable instance of Löb's rule, at bottom for this same proof predicate, would
then yield a derivation of bottom. This gives conditional negative nonprovability under syntactic
consistency and the Löb hypothesis. [Internal derivation and nonprovability](../../Silmaril/Logic/Halting/ZFC/Thms.lean) · [Second incompleteness](https://plato.stanford.edu/entries/goedel-incompleteness/#SecIncThe)

For the positive sentence, `StandardInterpretation` relates each code formula to its meaning in
the existing `ZFSet` model with von Neumann numerals. The resulting adequacy theorem and the
existing ZFC soundness theorem at that model send a hypothetical halting proof to a real successful
scan. Syntactic consistency then excludes that proof. This uses soundness for the designated
sentence as a sufficient alternative to global Σ₁ soundness. [Standard-model theorems](../../Silmaril/Logic/Halting/ZFC/Thms.lean) · [Von Neumann numerals](../../Silmaril/Logic/SetTheory/Nat.lean)

The scoped corollaries reuse the existing metatheoretic consistency result for exactly this
scoped derivation family, relative to Lean's `ZFSet` model. The negative corollary still requires
Löb's rule, and the positive corollary still requires standard accuracy of the code formulas.
[Scoped corollaries](../../Silmaril/Logic/Halting/ZFC/Scoped/Thms.lean) · [Existing consistency theorem](../../Silmaril/Logic/SetTheory/Thms.lean)

`NumericalCertificates.proofOfAcceptedCode` supplies the complementary proof direction when a
numeral formula has a ZFC existence proof and the concrete scheduling and acceptance checks
have ZFC proofs at that numeral. Existential introduction packages these local proofs into a
closed halting derivation. The certificate assumptions concern syntactic proofs and are separate
from `StandardInterpretation`, which concerns model truth. [Numerical certificates](../../Silmaril/Logic/Halting/ZFC/Thms.lean)

### Native finite proof certificates

The executable checker takes a finite tree, an undischarged context and a scoped goal.
It checks all constructors of the native classical derivation type, all nine named ZF
schemas and the scoped choice schema. The axiom leaves check the native distinctness
and freshness side conditions and lower names through a finite partial assignment.
Quantifier rules use native weakening and capture-avoiding instantiation.
[Certificate format and checker](../../Silmaril/Logic/Halting/ZFC/Certificates/Defs.lean)

`check_complete` recovers every native derivation object exactly from some certificate.
`exists_checkRefutation_iff` says that an accepted closed certificate of bottom exists
exactly when the scoped theory derives bottom. Given a decoder from naturals covering
the closed certificate type, `proofCoding` supplies the existing scan with a decoder
covering every closed native derivation. The next stage is a `Godel.Codec (Certificate 0) Nat`
for finite trees, including scoped formulas, named predicates and assignments. Its
decode-after-encode law supplies coverage, and `halts_iff_inconsistent` gives the resulting
scan's external halting equivalence. The PCF codec is an example of bounding decoder
recursion by the input code for indexed syntax.
[Certificate theorems and scan adapter](../../Silmaril/Logic/Halting/ZFC/Certificates/Thms.lean) · [Generic Gödel codec](../../Silmaril/Prelude/Godel/Defs.lean) · [PCF codec](../../Silmaril/Calculi/PCF/Godel/Defs.lean)

A blank-tape witness needs a compiler and a simulation theorem for the decoder,
checker and unbounded scan. The theorem must carry an accepted code to a finite
machine halt and recover an accepted code from every machine halt. Internal
arithmetization additionally needs concrete open formulas with the local ZFC proofs,
the standard-model interpretation, and the derivability conditions and diagonalization
for the Löb argument. [Scoped interfaces](../../Silmaril/Logic/Halting/ZFC/Defs.lean) · [External scan theorem](../../Silmaril/Logic/Halting/ZFC/Thms.lean)
