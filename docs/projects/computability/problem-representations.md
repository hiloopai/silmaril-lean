# Checked problem representations

The [representation API](../../../Silmaril/ProofFormats/ProblemRepresentation/Thms.lean)
starts from a partial decoder into a typed problem and the core's existing model
predicate. `PER.ofDecoder` relates successful inputs with the same decoded
problem. Pulling back `modelPER` instead compares truth in every model of one
shared model type. Both PERs have exactly the successful inputs as their support.
`decodePull_comp` composes these observations across partial frontend stages.
`checkEquivalent` reflects exact decoded equality when the core has decidable
equality. It returns false if either input fails to decode.

## Refinement and evidence

`DecodedRefines` is a preorder on supported raw inputs. The left side is
stronger: every model of the left side also models the right side, using the
same assignment or interpretation. Its symmetric part on typed problems is
`modelPER`. Satisfiability flows left to right, and unsatisfiability flows right
to left. The implication “left is satisfiable → right is satisfiable” alone
identifies every pair of satisfiable problems and gives a vacuous arrow out of
each unsatisfiable problem. The checked CNF example appends a unit clause and
exhibits a model excluded by the stronger formula, even though both remain
satisfiable.

When a change of model space is needed, `ModelMap` carries an explicit map and
a preservation proof. The maps compose, and the resulting map acts on a
satisfying witness. The useful content is the supplied transformation or the
fixed-model entailment. Arbitrary existence of a function between satisfying
witnesses can also collapse to implication under classical choice.

Solver certificates have their own format and checker. `Dimacs.lrat_replay`
transports acceptance of an unchanged trace across equality of the ordered
decoded clause database. Agreement on model sets alone does not justify
reusing LRAT clause identifiers. `ModelMap.unsat` transfers the logical
conclusion and leaves the target's proof trace in its original format.

## Format and DASL mapping

The DASL in use is **Data-Addressed Structures & Links**. The repository's
[ATProto DASL foundation](../../atproto-dasl.md) identifies its abstract tree
model and its separate DRISL/CID wire conventions. The
[logic syntax profile](../../dasl-logic-syntax.md) spells atoms as DASL strings,
preserves ordered lists, and allows explicit placement of expanded object
edges. These conventions give concrete typed relationships where the
repository supplies a grammar. [DASL specifications](https://dasl.ing/)

| Family | Standard representation and semantics | Checked scope in this slice |
| --- | --- | --- |
| SAT | DIMACS CNF uses `p cnf n m`, signed one-based variable indices and zero clause terminators. Clauses are disjunctions and the file is their conjunction. | The [headered reader](../../../Silmaril/ProofFormats/ProblemRepresentation/Concrete/Defs.lean) checks the clause count, variable upper bound and terminal clause boundary, then uses the existing typed `SAT.CNF` and total Boolean assignments. Its profile admits blank lines and preamble comment lines, LF or CRLF, space/tab/CR field separators and canonical signed decimal body tokens. It distinguishes an empty formula from a formula with an empty clause. The stream writer round trip is proved for zero-free clauses. The proposed Silmaril SAT profile below shares the same ordered core. |
| SMT | SMT-LIB scripts declare sorted symbols, assert Boolean formulas in a selected logic, and issue satisfiability queries. | Reuses the [single-query Bool/Real decoder](../../../Silmaril/Logic/Smt/Lra/Script/Defs.lean) with a `QF_LRA` tag, declaration prefix, assertions, terminal `check-sat` and optional `exit`. Its typed core admits piecewise-affine terms with rational literals and mathematical real semantics. Support is exactly the repository parser's dialect. Its [expanded DASL adapter](../../../Silmaril/ProofFormats/ProblemRepresentation/Dasl/Thms.lean) applies the existing string/list convention to the sequence of command forms and proves exact agreement with the text frontend after S-expression reading. This establishes a structural presentation of that fragment. A dedicated SMT DASL schema, complete SMT-LIB grammar coverage, incremental commands, and a DRISL byte round trip are outside the result. |
| LP | LP files and MPS encode linear rows, an objective, variable bounds and names. In a feasibility problem, variables range over reals and the rows are constraints. Asking if some feasible point reaches an objective threshold adds a linear row. | A linear feasibility query can be stated in QF_LRA with `Real` declarations and affine assertions. That is a standards mapping. There is no LP/MPS importer, optimizer equivalence, or LP DASL application layout here. |
| ILP | Integer variable declarations add integrality to linear feasibility. MPS has integer marker records and integer bound types. An all-integer feasibility query with integer coefficients can be written in QF_LIA. Rational rows can first be cleared by positive common denominators. | The standards mapping retains integrality. The real relaxation gives the direction ILP SAT → LP SAT for compatible rows and bounds. This slice supplies no checked ILP normalization, LP/MPS importer for integrality, or ILP DASL application layout. |
| FOL | TPTP FOF carries a formula with a name and role. Satisfiability applies to the axiom set. Refutation of a conjecture uses the axioms with the negated conjecture. | Reuses the [existing one-sorted DASL formula profile](../../../Silmaril/ProofFormats/DaslSyntax/FOL/Thms.lean), with disjoint function/relation label namespaces, explicit arity-preserving labels, bound indices, and depth-zero sentences. The example checks exact recovery across inline and linked placements. The existing profile has a derivability-to-validity theorem. TPTP source parsing, role/context preservation, many-sorted interchange, and superposition certificates are outside this adapter. |

Primary sources for the format rows are the [DIMACS Challenge suggested
format](https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/satformat.ps), the
[SMT-LIB standard](https://smt-lib.org/language.shtml) and
[logic declarations](https://smt-lib.org/logics-all.shtml), the
[LP/MPS format reference](https://docs.gurobi.com/projects/optimizer/en/current/reference/fileformats/modelformats.html),
and the [TPTP language reference](https://tptp.org/UserDocs/TPTPLanguage/TPTPLanguage.shtml).

The DASL checks above are on expanded values. A root can only be paired with
its expansion using the repository's naming and resolution hypotheses.
Placement conformance, link resolution, wire acceptance and CID authentication
remain separate checks.

## Proposed Silmaril SAT profile

The profile applies the repository's DASL string/list convention to ordered
CNF. The outer list starts with the inline string `"cnf"`. Each remaining
element is a clause, represented by a list of canonical signed decimal strings.
For example, `["cnf", ["1"], ["-1"], ["2", "-12", "2"]]` represents
`[[1], [-1], [2, -12, 2]]`. Order and repetitions survive at both list
levels. `["cnf"]` is the empty formula and `["cnf", []]` contains the
empty clause. The list boundary delimits a clause. Literal strings exclude
`"0"`, sign variants such as `"+1"` and `"-0"`, leading zeros, digit
separators, and malformed decimals. Nonzero integers have no fixed-width
bound. DIMACS header counts and variable bounds are checked by the text reader
and discarded when it decodes to the ordered core.

The [SAT codec and laws](../../../Silmaril/ProofFormats/ProblemRepresentation/Dasl/Sat/Thms.lean)
prove recovery after encoding for exactly the zero-free CNF fragment, under
every placement. Successful reads recover the canonical S-expression after
opening wrappers. This also explains the difference between the two
[examples](../../../Silmaril/ProofFormats/ProblemRepresentation/Dasl/Sat/Examples.lean):
the inline value has only lists and strings, and the fully linked expanded
value wraps each clause and literal child in a resolved object wrapper.

The shared decoder PER accepts expanded values and DIMACS texts into the
same ordered database. Its restriction to text is the existing DIMACS PER.
Every accepted DIMACS text is related to each rendering of its decoded
formula. Related inputs have the same models and the same acceptance result
for a given LRAT trace. The example replays a trace using the first two unit
clauses against the linked representation. The profile is a proposed
Silmaril application convention. The codec operates on expanded values.
Placement conformance, unresolved link handling, DRISL wire validity, and
CID authentication have their own validation boundaries.

## Size observations

Each entry is kernel checked in the [examples module](../../../Silmaril/ProofFormats/ProblemRepresentation/Examples.lean).
Both pairs pass exact decoded equality.

| Problem | UTF-8 bytes | Structure |
| --- | --- | --- |
| DIMACS implication chain | 45 as one clause per line, 68 with a comment and reflowed clauses | Both have 5 clauses and 9 literal occurrences. The core writer emits 14 integer tokens, including terminators. |
| SMT-LIB three-unit job within a deadline | 164 in the short script, 186 with a comment, reflowed assertion and `exit` | The parsed command forms have 34 and 36 S-expression nodes respectively. Both decode to the same three typed assertions. |

Byte size counts the actual UTF-8 input including layout and comments.
The S-expression node count charges one per list or atom, including command
operators and declarations. The figures measure these inputs and their stated
projections. They give no serialized DASL/CID cost or complexity bound.

```sh
make check CHECK_TARGETS='+Silmaril.ProofFormats.ProblemRepresentation.Audits'
```

The scoped build checks the dependency closure under `--wfail` and audits
transitive axioms against `propext`, `Classical.choice`, and `Quot.sound`.
