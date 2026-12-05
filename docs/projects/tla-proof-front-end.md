# Constant-level TLA+ proof obligations and nested formula proofs

`Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Thms` exposes a constant-level
proof profile for one standalone source module. `prepare` parses source and
returns its module assumptions and theorem obligations in declaration order.
Each obligation has a goal, its preceding module assumptions, its own
`ASSUME … PROVE` hypotheses, and the scoped `FormulaProof`. `proofSteps`
lists the outermost assertions before QED. Each assertion has its own
`proof`. `sourceProof` records the flat proof leaf or the leaf after QED.
[Definitions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Defs.lean) ·
[Soundness statement](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Thms.lean)

## Scope and denotation

- The admitted statements are expression assumptions, expression theorems and
  plain `ASSUME … PROVE` theorems with a flat list of expression hypotheses.
  In a named theorem, a whole hypothesis can carry a parameterless label.
  Each admitted hypothesis and goal must have constant level and lower in the
  existing core data profile without external primitives. Definitions and
  declarations use the existing resolver and level checks. Module composition,
  proof directives, `NEW`, boxed forms, nested
  `ASSUME … PROVE` hypotheses and general expression labels are outside this profile.
  [Semantic coverage baseline](tla-semantic-coverage.md) ·
  [Data lowering](tla-data-elab.md)
- For expression statements the projection uses the equivalent nullary
  definitions described in TLA+2 §4.1. Anonymous expressions, local hypotheses
  rule conclusions and step goals use generated names outside parsed
  identifier syntax. Named `ASSUME … PROVE` statements enter citation scope
  as rules. Module facts and theorem obligations carry their original
  zero-based source unit index. Resolver, level and lowering diagnostics
  carry projected paths, which can shift when hypotheses or steps add
  definitions.
  [TLA+ Version 2, §§4.1–4.2](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=7)
- A `BY` or `BY ONLY` citation can name an earlier module assumption or
  theorem. In the proof of `T`, `T!H` can cite the whole local hypothesis
  labelled `H ::`. Labels must be unique within their theorem and introduce
  no bare expression names. The proof profile restricts `T!H` to the
  owning proof, where the hypothesis is a known fact. That restriction
  leaves out the general use of subexpression names as formulas. Bare
  forward and self citations, other selectors, formula citations and module
  citations are rejected. A scoped theorem citation records its source unit,
  independently of its proof status.
  [TLA+ Version 2, §6.4](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=18) ·
  [TLA+ Version 2, §§7.2–7.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=22) ·
  [TLA+ Version 2, §7.6.2](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=34) ·
  [TLAPS known and usable facts](https://proofs.tlapl.us/doc/web/content/Documentation/Tutorial/Hierarchical_proofs.html) ·
  [TLAPS prover tactics](https://proofs.tlapl.us/doc/web/content/Documentation/Tutorial/Tactics.html)
- A `BY` or `BY ONLY` leaf with at least one fact can add `DEF` names. Each
  must name a source operator definition declared before the citing theorem.
  As in TLAPS, a source operator definition is usable at a leaf only when
  that leaf names it. `Unresolved.byFacts` records the cited definitions'
  source units. A missing or later definition, a `LET` definition, a formal
  parameter, a constant, a statement name, a label or a selector is rejected
  at the citing theorem with `definitionNotInScope` or
  `unsupportedCitation`. Statement names used as formulas are always
  expanded, as before. `USE`, `HIDE` and their implicit facts are outside
  the profile.
  [TLA+ Version 2, §§7.2–7.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=22) ·
  [TLAPS tactics and definitions](https://proofs.tlapl.us/doc/web/content/Documentation/Tutorial/Tactics.html)
- Each proof block contains one or more named formula assertions and ends in
  `QED` with a leaf proof. An assertion can itself have a proof block. The
  surface parser allows up to 99 blocks followed by a leaf on a path.
  Assertions use explicit
  numeric headers such as `<1>a.`. A child block's level must exceed its
  parent's. QED may carry a fresh numeric label or be anonymous.
  Headers and references use canonical decimal spelling and levels below
  SANY's integer limit of `2^31`. Unnamed assertions, non-formula steps,
  blocks attached to QED, and step references inside formula expressions are
  outside the profile. Step goals lower in the same constant-level profile as
  the theorem, using module names from before the theorem's declaration.
- A citation such as `<1>a` names a strictly earlier assertion in its own
  block or in a still-enclosing block. Opening a subproof inherits the
  enclosing scope as it stood before the assertion. Closing it makes the
  assertion available to following steps and QED in the enclosing block.
  Labels declared in the child go out of scope. Sibling subproofs may reuse
  the same numeric step names. The current assertion, future assertions and
  QED labels are excluded from citation scope. Relative step references and
  `!` selectors on step citations are outside the profile.
  [TLAPS hierarchical proofs](https://proofs.tlapl.us/doc/web/content/Documentation/Tutorial/Hierarchical_proofs.html)

`Obligation.Valid` says that for every valuation in a chosen data
interpretation, if the preceding module assumptions and the local hypotheses
evaluate to that interpretation's true value, so does the goal. All
expressions share the same data operations, Boolean policy and valuation.
This is the semantic judgment for the extracted obligation. The source
checker retains the `ONLY` flag and uses only explicitly listed facts as
direct evidence for either `BY` or `BY ONLY`. In the reference, preceding
module assumptions and theorems are known and none are usable by default.
The expression hypotheses of a named theorem and earlier visible assertions
are known within the proof. This checker uses a labelled assertion only when
the current leaf cites it and the assertion's proof has already been certified.
`BY ONLY` restricts usable facts to the cited facts and known domain
formulas. This profile has no domain formulas from declarations.
[*Specifying Systems*, §§17.5.6–17.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=352) ·
[TLA+ Version 2, §§7.2–7.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=22) ·
[TLA+ Version 2, §8.2](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=38)

## Evidence

- **Unresolved.** Preparation records missing proofs, `OMITTED`, `OBVIOUS`
  and well-scoped `BY` or `BY ONLY` leaves. Every assertion and QED must earn
  a certificate to complete a hierarchical proof, including in subproofs.
  An unresolved assertion blocks certification even if QED leaves it uncited.
  Rejected parse, scope or unsupported forms produce a diagnostic.
- **Exact reuse.** `Obligation.checkExact` checks a single module assumption
  or local hypothesis or a certified earlier step cited by `BY` or `BY ONLY`
  at each leaf. `Context.checkExact` also checks single citations of earlier
  named formula theorems. It processes obligations in declaration order and
  assertions in proof order.
- **Rule application.** A `BY` or `BY ONLY` leaf can cite one
  earlier certified `ASSUME … PROVE` theorem and facts that match every
  local premise. The other citations may be preceding named module
  assumptions, labelled hypotheses of the current theorem, and certified
  earlier formula theorems or assertions. A matching fact can discharge multiple
  identical premises. The rule conclusion must match the current goal.
  Both formula and rule reuse check declaration order and carry evidence
  that the reused certificate's module assumptions remain in scope. Those
  assumptions travel with the certificate, including under `ONLY`. To
  discharge a rule's local premise directly with a module assumption or a
  local hypothesis, the current leaf must cite it. Assertion certificates
  share the enclosing theorem's module assumptions and local hypotheses.
- **Term matching.** Exact reuse compares expanded typed data terms. The
  matcher covers rigid declaration identities, numerals, Boolean literals,
  `BOOLEAN`, witness slots, external applications and structurally matching
  equality, membership, negation, binary connectives, junction lists, set
  enumerations and bounded or unbounded `\A`/`\E`. Witness slots must agree
  exactly, so a bound occurrence must refer to the same binder. A successful
  `ExactCertificate` carries the Lean equality and the in-scope evidence.
  A subproof certifies its assertion in the same denoted context as the
  enclosing theorem. Its QED supplies the certificate used for later
  citations of that assertion. `ExactCertificate.sound` gives the semantic
  judgment in every data interpretation. Both checker entry points expose a
  `checkExact_sound` theorem. A failed match, an uncovered premise or a theorem
  citation without a certificate leaves the proof unresolved. Multiple
  citations require exactly one conditional rule.
- **Definition use.** `prepare` stores `LeafViews` with each leaf: its goal,
  its cited formulas and the hypotheses of a cited rule, lowered by
  `DataElab.lowerDefinitionKeeping`. In those views every source operator
  definition outside the leaf's `DEF` list stays an external application at
  its arity. Listed definitions expand through the lowerer's binding-identity
  environments. Actuals are lowered in the caller's scope before the body is
  entered, and each binder expansion takes a fresh witness slot, so a binder
  in the body cannot capture a variable of an actual. A hidden definition
  inside an unfolded body stays folded. A definition with an operator
  parameter has no folded view, so leaving it hidden fails the leaf. Every
  comparison the checker makes must succeed both on the folded views and on
  the expanded terms. Only the expanded equality enters `ExactCertificate`,
  so soundness does not depend on the views. They only restrict which facts
  a leaf may use.
- **Supplied.** A Lean caller can separately furnish `SuppliedEvidence` for
  `Obligation.Valid`. Its proof is scoped to the supplied interpretation and
  does not change the source proof status.
- **Alethe replay.** The Boolean/equality export proves `Obligation.Valid`
  by replaying a propositional refutation of the lowered hypotheses and
  negated goal. [Supported fragment and reproduction](tla-alethe.md)

`Rule` is certified under its own local hypotheses using `Result`.
`Applied` cites `First` and `One` for the two local premises. `WithLocal`
cites its own `WithLocal!K` for the second premise.

```tla
---- MODULE ExactFacts ----
CONSTANT C, D, E
ASSUME Zero == C = 0
ASSUME Result == E = 2
THEOREM First == C = 0 BY ONLY Zero
THEOREM Rule == ASSUME H :: C = 0, K :: D = 1 PROVE E = 2 BY ONLY Result
ASSUME One == D = 1
THEOREM Applied == E = 2 BY ONLY Rule, First, One
THEOREM WithLocal == ASSUME K :: D = 1 PROVE E = 2 BY First, WithLocal!K, Rule
THEOREM BySteps == ASSUME K :: D = 1 PROVE E = 2
<1>a. C = 0 BY First
<1>b. E = 2
  <2>a. D = 1 BY ONLY BySteps!K
  <2> QED BY ONLY Rule, <1>a, <2>a
<1> QED BY <1>b
====
```

`T` unfolds `Id` to match its own hypothesis. `Hidden` has the same
statement without `DEF Id` and stays unresolved. In `Actual`, `Has(y)`
unfolds without capturing the caller's `y`, so it matches `H`. `Captured`
cites the captured reading and stays unresolved.

```tla
---- MODULE DefinitionUse ----
Id(p) == p
THEOREM T == ASSUME H :: TRUE PROVE Id(TRUE) BY T!H DEF Id
THEOREM Hidden == ASSUME H :: TRUE PROVE Id(TRUE) BY Hidden!H
Has(a) == \E y \in {0, 1} : y = a
THEOREM Actual == ASSUME H :: \A y \in {0, 1} : \E z \in {0, 1} : z = y
  PROVE \A y \in {0, 1} : Has(y) BY Actual!H DEF Has
THEOREM Captured == ASSUME H :: \A y \in {0, 1} : \E z \in {0, 1} : z = z
  PROVE \A y \in {0, 1} : Has(y) BY Captured!H DEF Has
====
```

The soundness theorem covers these exact rules over the landed data
denotation. General source proof checking, TLAPS correspondence and
whole-module validity are outside the contract.

The TLA+ Version 2 guide cited here is dated 11 December 2018, with PDF
SHA-256 `ace1b572ff0c80965de6db654dae69847ec63debe11c595c428d7367ea194951`.
[Reference PDF](https://lamport.azurewebsites.net/tla/tla2-guide.pdf)

## Verification

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Examples
```

The parsed examples cover exact matching, chained rule applications, both
leaf forms, missing or mismatched premises, mismatched goals, and uncertified
or out-of-scope citations. The nested regressions exercise three blocks on
one path, citations to earlier enclosing assertions, reuse of completed
assertions, rule application, owning-hypothesis citations, and reuse of
the same numeric name in separate sibling blocks. They check failed
certification for missing or mismatched QED, an omitted inner step, and
uncited rule premises under both `BY` and `BY ONLY`.
The definition regressions certify `Id(TRUE)` from `H :: TRUE` with
`DEF Id`, and leave it unresolved without `DEF`. They unfold the nonidentity
`Equal(n) == C = n` in goals, hypotheses and a rule's premise and
conclusion, and reject a wrong actual or the wrong `DEF` list. A nested
`Twice(q) == Id(Id(q))` needs both `DEF Twice, Id`, and `Call(Id, TRUE)`
needs both `Call` and its operator argument. The capture pair, a step leaf
with `DEF`, and the out-of-scope `DEF` and `USE` rejections are in the same
module, which also fixes the axiom closure of both `checkExact_sound`
theorems with `#guard_msgs`.
The same module proves an example of separately supplied Lean evidence.
[Regressions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Examples.lean)

SANY v1.7.4 resolves explicit numeric citations across levels to earlier
enclosing assertions. It accepts reusing a completed parent assertion and
repeating an inner step name in separate sibling blocks. It rejects forward
references, wrong-level references, and attempts to cite a fresh private
label after its block closes, including from a sibling subproof. The
`<1>parent!<2>inner` and `T!<1>step` spellings are SANY syntax errors.
SANY also resolves a reference to the assertion being proved, accepts
subproofs of QED, and supports selectors into labelled expressions. This
profile confines evidence to completed formula assertions, explicit leaf
citations and whole owning hypotheses. SANY checks source forms and
reference resolution. Lean checks certificate validity.
SANY v1.7.4 accepts the definition regression module and the
`Id`/`T` statement. It rejects `DEF` of a missing, later or `LET`-local
name, a formal parameter, a constant, a label and `T!H`, in each case
because the DEF entry does not describe a defined operator. It accepts
`DEF` of an assumption or theorem name, including the theorem being
proved. This profile rejects those forms, because it always expands
statement names. The
`tla2tools.jar` SHA-256 is
`936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`.
[SANY distribution](https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4)
