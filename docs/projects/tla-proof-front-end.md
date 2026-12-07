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
  `NEW` in theorem statements, boxed forms and nested `ASSUME … PROVE`
  hypotheses are outside this profile. `USE`, `HIDE`, labels in operator
  definitions and single label selections are admitted in the subset
  described below, as are unnamed `WITNESS` steps with one bounded witness
  and `SUFFICES ASSUME NEW x \in S PROVE P` steps, unnamed or named, unnamed
  `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P` steps, unnamed
  `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` steps, unnamed
  `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₘ \in Sₘ, H₁, …, Hₖ PROVE F` steps, unnamed
  `SUFFICES F` steps for a formula `F`, unnamed
  `SUFFICES ASSUME H PROVE F` steps for formulas `H` and `F`, unnamed
  `TAKE x \in S` steps on a goal written `\A y \in S : P`, unnamed
  `PICK x \in S : P` steps, unnamed `HAVE F` steps on a goal written
  `H => G`, and pairs of named `CASE` steps with complementary conditions.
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
  expanded, as before. A `BY` leaf may list only definitions, as in
  `BY DEF Id`.
  [TLA+ Version 2, §§7.2–7.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=22) ·
  [TLAPS tactics and definitions](https://proofs.tlapl.us/doc/web/content/Documentation/Tutorial/Tactics.html)
- `USE` and `HIDE` change the usable facts and usable definitions, as in
  TLA+2 §§7.2.1, 7.5.3. They appear as module units or as unnamed steps
  such as `<1> USE H DEF Id` at the level of their block. A fact must be a
  name the same position could cite in `BY`: an earlier module assumption or
  theorem, a visible step, or in the owning proof a labelled hypothesis
  `T!H`. A definition must be a name the same position could list in `DEF`.
  Each name resolves where the directive appears. A missing, later, private
  or current step and the theorem being proved fail there with the scope
  diagnostics above. A module unit affects the following statements. A step
  affects the rest of its block, including the proofs of later steps. A
  child proof starts from its parent's usable state at its assertion. Its
  directives end with the child. `USE ONLY` makes only its own facts usable
  and adds its definitions. `HIDE` removes names from the usable sets.
  Hiding a name that is not usable has no effect. A directive makes known facts
  usable. It adds no premise.
  [TLA+ Version 2, §§7.2.1, 7.5.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=22)
- A label `lab(x, y) :: e` can appear in the body of a top-level operator
  definition `F(p) == …` with an identifier head, including a `LOCAL` one.
  As in the TLA+2 fine print, its parameters must be distinct and exactly the
  identifiers bound between the label and its containing label, or the start
  of the body. The formals of `F` are not label parameters. Labels with the same
  containing label, or none, must have different names. An expression
  `F(A)!lab(B, C)` names `e` with `A` for `p` and `B`, `C` for the label's
  parameters in their written order. It can appear in a definition after `F`,
  a theorem or assumption, a hypothesis or a step assertion. `lab` must have
  no containing label, and the numbers of arguments must match. A forward or
  self selection, a nested label, a hypothesis label such as `T!H`, a label of
  a constant and a wrong arity are rejected. So are labels in statements, in
  `LET`, `LAMBDA` or `EXCEPT`, in arguments of action or temporal operators
  such as prime and `ENABLED`, and in non-identifier definitions. Chained
  (`F!l1!l2`), positional, structural and argument selectors are outside the
  profile. A selection is not a fact and cannot be named in `BY`, `USE` or
  `DEF`.
  [TLA+ Version 2, §6.1](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=12)
- `OBVIOUS` and every `BY` leaf use the leaf's own facts followed by the
  usable facts it does not cite. `BY ONLY` leaves out the usable facts.
  The leaf's `DEF` names and the usable definitions are unfolded, under
  `ONLY` as well. `Obligation.usable` and `FormulaStep.usable` record those
  facts and the source units of those definitions for each QED or flat leaf.
  Formula facts, `MODULE` names, named directive steps, empty directives
  and `HIDE` of a hypothesis are rejected. In the reference, the hypotheses
  of an unnamed theorem and the assertions of unnamed steps are usable by
  default. Every step in this profile is named. Unlike the reference, an
  unnamed theorem's hypotheses are never usable here, so its leaves stay
  unresolved. No fact is usable without `USE` or a citation.
  [TLA+ Version 2, §7.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=25)
- Each proof block contains one or more named formula assertions and ends in
  `QED` with a leaf proof. An assertion can itself have a proof block. The
  surface parser allows up to 99 blocks followed by a leaf on a path.
  Assertions use explicit
  numeric headers such as `<1>a.`. A block can also contain unnamed `USE`,
  `HIDE`, `WITNESS`, `SUFFICES ASSUME NEW`, formula `SUFFICES`,
  `SUFFICES ASSUME H PROVE F`, `TAKE`, `PICK` and `HAVE` steps. A child block's level must exceed its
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
checker retains the `ONLY` flag. For a `BY` leaf, the direct evidence is the
cited facts followed by the facts made usable by `USE`. For `BY ONLY` it is
the cited facts alone. In the reference, preceding module assumptions and
theorems are known and none are usable by default. The expression hypotheses
of a named theorem and earlier visible assertions are known within the proof.
This checker uses a labelled assertion only when the current leaf cites it or
a `USE` in scope names it, and the assertion's proof has already been certified.
`BY ONLY` restricts usable facts to the cited facts and known domain
formulas, and keeps the usable definitions. This profile has no domain
formulas from declarations.
[*Specifying Systems*, §§17.5.6–17.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=352) ·
[TLA+ Version 2, §§7.2–7.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=22) ·
[TLA+ Version 2, §8.2](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=38)

## Evidence

- **Unresolved.** Preparation records missing proofs, `OMITTED`, `OBVIOUS`
  and well-scoped `BY` or `BY ONLY` leaves with their usable facts and
  definitions. Missing and `OMITTED` leaves are never certified. Every assertion and QED must earn
  a certificate to complete a hierarchical proof, including in subproofs.
  An unresolved assertion blocks certification even if QED leaves it uncited.
  Rejected parse, scope or unsupported forms produce a diagnostic.
- **Exact reuse.** `Obligation.checkExact` checks a leaf whose single usable
  fact is a module assumption, a local hypothesis or a certified earlier step. `Context.checkExact` also checks single citations of earlier
  named formula theorems. It processes obligations in declaration order and
  assertions in proof order.
- **Rule application.** A leaf whose usable facts include one
  earlier certified `ASSUME … PROVE` theorem can apply it when the other usable
  facts match every local premise. The other citations may be preceding named module
  assumptions, labelled hypotheses of the current theorem, and certified
  earlier formula theorems or assertions. A matching fact can discharge multiple
  identical premises. The rule conclusion must match the current goal.
  Both formula and rule reuse check declaration order and carry evidence
  that the reused certificate's module assumptions remain in scope. Those
  assumptions travel with the certificate, including under `ONLY`. To
  discharge a rule's local premise directly with a module assumption or a
  local hypothesis, it must be usable at the current leaf. Assertion certificates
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
  citation without a certificate leaves the proof unresolved. Several usable
  facts require exactly one conditional rule. The search is unchanged, so
  making an extra fact usable can leave a leaf unresolved that certifies
  without it. `HIDE` or `ONLY` removes the extra fact.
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
  a leaf may use. Usable definitions from `USE … DEF` expand in the same way.
- **Label selection.** The projection adds, after `F`, a definition
  `F!lab(p, x, y) == e` that source cannot name, and removes labels from the
  body of `F`. A selection becomes a call of that definition. The existing
  resolver resolves its actuals where the selection is written, and the
  lowerer substitutes them by binding identity with fresh binder slots. A
  binder in `e` therefore cannot capture a variable of an actual, and an
  actual that names a caller binder with the name of a formal or label
  parameter keeps the caller's binder. A selection always expands, even when
  `F` is hidden. Source definitions inside `e` stay folded unless the leaf
  can use them. The checker, its matcher and the certificates are unchanged.
  Soundness does not depend on how a selection is projected: certificates
  relate the lowered terms, whatever source produced them.
- **Witness steps.** `ExactCertificate.witness` proves `\E x \in S : P` from
  a certificate for `e \in S` and one for an instance of `P`, when
  `instantiatesAt` checks that the instance is `P` with `e` for `x`. The
  check is proved sound in Lean: the instance evaluates like `P` with `x`
  bound to the value of `e`. See [WITNESS steps](#witness-steps).
- **SUFFICES steps.** `ExactCertificate.suffices` proves the current goal
  from a certificate of the step's proof, which may use `\A x \in S : P`,
  and a certificate of the rest of the block for `P` with a fresh rigid
  constant `c` for `x`, under the further hypothesis `c \in S`. The checker
  requires `c` to be fresh and the reduced goal to be the instance of `P` at
  `c`. Lean proves the rule sound by changing the value of `c`. See
  [SUFFICES ASSUME NEW steps](#suffices-assume-new-steps).
- **SUFFICES formula steps.** `ExactCertificate.cut` proves the current goal
  from a certificate of the step's proof, which may use `F`, and a
  certificate of the rest of the block for `F` in the unchanged context.
  Lean proves the rule sound directly: the second certificate gives `F`,
  which completes the context of the first. See
  [SUFFICES formula steps](#suffices-formula-steps).
- **TAKE steps.** A `TAKE x \in S` step builds the same
  `ExactCertificate.suffices`, with the current goal as the assertion. That
  rule's domain equality is what restricts `S` to the goal's own domain. See
  [TAKE steps](#take-steps).
- **PICK steps.** `ExactCertificate.pick` proves the current goal `G` by
  existential elimination. It combines a certificate of the step's proof for
  `\E x \in S : P` with a certificate of the rest of the block for `G`, under
  the further hypotheses `c \in S` and `P` with a fresh rigid constant `c` for
  `x`. The checker requires `c` to be fresh in the existential, `G`, the module
  assumptions and the local hypotheses, and `P` to be Boolean-valued. Lean
  proves the rule sound by giving `c` the value the existential provides. See
  [PICK steps](#pick-steps).
- **HAVE steps.** `ExactCertificate.have` proves the current goal `H => G`
  from a certificate of `F` with `H` as a further hypothesis and a
  certificate of `G` with `F` as a further hypothesis. The checker requires
  `H` to be Boolean-valued and compares the separately lowered `H` and `G`
  with the goal's parts up to binder slots. Lean proves the rule sound by
  cases on the value of `H`. See [HAVE steps](#have-steps).
- **Usable context.** `USE`, `HIDE` and `ONLY` only choose the facts and
  definitions offered to the checks above. Every certificate still names an
  in-scope assumption or hypothesis, a certified step, or a certified earlier
  theorem. Soundness does not depend on these directives.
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

In `Steps`, `USE` makes `H` and `Id` usable and `OBVIOUS` certifies.
`Hidden` hides the usable fact and stays unresolved. In `Nested`, the child
proof of `<1>a` certifies from its own `USE A`. That `USE` does not reach QED,
which stays unresolved. The module-level `USE Rule` supplies the certified
rule to `Applied`. `Only` drops it and stays unresolved.

```tla
---- MODULE UsableContext ----
CONSTANT C, D, E
Id(p) == p
ASSUME A == C = 0
ASSUME One == D = 1
ASSUME Result == E = 2
THEOREM Steps == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE Steps!H DEF Id
<1> QED OBVIOUS
THEOREM Hidden == Id(C = 0)
<1> USE A DEF Id
<1> HIDE A
<1> QED OBVIOUS
THEOREM Nested == C = 0
<1>a. C = 0
  <2> USE A
  <2> QED OBVIOUS
<1> QED OBVIOUS
THEOREM Rule == ASSUME H :: C = 0, K :: D = 1 PROVE E = 2 BY ONLY Result
USE Rule
THEOREM Applied == E = 2 BY A, One
THEOREM Only == E = 2 BY ONLY A, One
====
```

In `LabelSelection`, `F(C)!lab(1)` is `1 = C` and certifies from `H`
without `DEF F`. `Inner` stays unresolved because `Id` inside the selected
expression is hidden. `Order` passes the actuals in the label's parameter
order `lab(y, x)`. In `Shadowed`, the caller's `c` is the actual and is not
replaced by the formal's actual `2`. In `Actual`, the actual `y` is not
captured by the selected expression's `\E y`, and `Captured` stays unresolved.

```tla
---- MODULE LabelSelection ----
CONSTANT C, D
Id(p) == p
F(c) == \A x \in {0, 1} : lab(x) :: x = c
THEOREM Selected == ASSUME H :: 1 = C PROVE F(C)!lab(1) BY Selected!H
G(c) == \A x \in {0, 1} : lab(x) :: Id(x) = c
THEOREM Inner == ASSUME H :: 1 = C PROVE G(C)!lab(1) BY Inner!H
Swap(c) == \A x, y \in {0, 1} : lab(y, x) :: x = c /\ y = D
THEOREM Order == ASSUME H :: 0 = C /\ 1 = D PROVE Swap(C)!lab(1, 0) BY Order!H
THEOREM Shadowed == ASSUME H :: \A c \in {0, 1} : c = 2
  PROVE \A c \in {0, 1} : F(2)!lab(c) BY Shadowed!H
Ex(a) == \A x \in {0, 1} : lab(x) :: \E y \in D : y = x
THEOREM Actual == ASSUME H :: \A y \in {0, 1} : \E z \in D : z = y
  PROVE \A y \in {0, 1} : Ex(C)!lab(y) BY Actual!H
THEOREM Captured == ASSUME H :: \A y \in {0, 1} : \E z \in D : z = z
  PROVE \A y \in {0, 1} : Ex(C)!lab(y) BY Captured!H
====
```

`prepareWithView` also returns the projected module the obligations were
lowered from, which the [instance theorem import](tla-instance-theorems.md)
replays in a host. The opt-in `prepareWithInstances` also admits named nullary
`INSTANCE` definitions, keeps them out of the projection and resolves a `BY`
citation `I!T` of a later statement as `FactRef.instanceTheorem`. The exact
checker certifies nothing from that citation; the
[instance citation adapter](tla-instance-theorems.md#host-proofs-that-cite-an-imported-theorem)
does. `prepare` and `prepareWithView` still reject both. The soundness theorem covers these exact rules over the landed data
denotation. General source proof checking, TLAPS correspondence and
whole-module validity are outside the contract.

The TLA+ Version 2 guide cited here is dated 11 December 2018, with PDF
SHA-256 `ace1b572ff0c80965de6db654dae69847ec63debe11c595c428d7367ea194951`.
[Reference PDF](https://lamport.azurewebsites.net/tla/tla2-guide.pdf)

## WITNESS steps

TLA+2 §7.5.6 lets `WITNESS e \in S` prove a current goal `\E x \in S : P`.
The domain formula `e \in S` must be easily provable from the usable facts,
and the instance of `P` at `e` becomes the goal. The profile admits an
unnamed `<n> WITNESS e \in S` step whose current goal, after label
rewriting, is written as one bounded `\E` with one identifier. The current
goal is the theorem's goal or, in a subproof, its assertion.
[TLA+ Version 2, §7.5.6](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=32)

- **Scope.** The projection adds `e \in S` and `LET x == e IN P` as generated
  expression definitions in the statement's scope. The resolver therefore
  resolves `e` where the step is written, outside the binder. The bound `x`,
  a `LET`-local name of `P` and a later definition are not in scope and fail
  with a resolution diagnostic. The lowerer substitutes `e` by binding
  identity with fresh binder slots, so a binder in `P` or in an unfolded
  definition cannot capture a name in `e`. Both formulas must lower at
  constant level, so a `VARIABLE` witness is rejected.
- **Domain.** The domain formula is an implicit `OBVIOUS` leaf over the
  facts and definitions usable at the step. It certifies like any other leaf,
  for example from a usable module assumption or a hypothesis made usable by
  `USE`. The folded goal domain and the folded `S` of the step must agree, so
  a hidden definition such as `Dom == D` must be usable when the step writes
  `D`. The domain formula then does not become usable. tlapm proves it inside
  the generated `SUFFICES` proof, which differs from the guide's text.
- **Instance.** The rest of the block, including its QED, proves the
  instance. Its leaves use the instance as their goal. Every assertion and QED
  must still certify.
- **Rule.** Both checkers combine the domain and instance
  certificates when the lowered goal is `\E` with slot `s`, domain `S` and
  body `P`, and the lowered domain formula is `e \in S`. `instantiatesAt s e`
  first requires `e` to be witness-free. It then compares the instance with `P`
  and relates their binder slots. Each occurrence of `s` in `P` must be `e`.
  The fragment is rigid declarations, numerals, Boolean literals, `BOOLEAN`,
  equality, membership, negation, binary connectives, junction lists, set
  enumerations and bounded or unbounded `\A`/`\E`. In `e` it has no binders.
  A failed check leaves the theorem unresolved. The soundness proof shows that
  the instance evaluates like `P` with `s` bound to the value of `e`, so
  the domain and the instance give an element of `S` that satisfies `P`.
- **Limits.** `WITNESS` without `\in`, with `\notin`, with several
  expressions, on an unbounded or non-existential goal, on a goal named by a
  definition, a second `WITNESS` on the instance, and a named `WITNESS` step
  fail with `unsupportedWitness`, or `unsupportedProof` for the named step.
  A domain that differs from the goal's stays unresolved, where tlapm would
  require `T \subseteq S`.

In `Witness`, `USE` makes `H` usable for the domain formula `1 \in D`, and
`K` proves the instance `C = 1`. `Captured` stays unresolved, because `P(1)`
is `\E y \in D : y = 1`, not the captured reading.

```tla
---- MODULE Witness ----
CONSTANT C, D
P(a) == \E y \in D : y = a
THEOREM Witness == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE Witness!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Witness!K
THEOREM Captured == ASSUME H :: 1 \in D, K :: \E z \in D : z = z
  PROVE \E y \in D : P(y)
<1> USE Captured!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Captured!K DEF P
====
```

## SUFFICES ASSUME NEW steps

TLA+2 §7.4.4 lets `SUFFICES A` reduce the current goal to `A`. At the start
of the step's proof, `A` is known and usable, and that proof must prove the
current goal. When `A` is `ASSUME NEW x \in S PROVE P`, the rest of the block
declares `x`, its domain formula `x \in S` is known and usable, and `P` is
the current goal. §4.2 gives `ASSUME NEW x \in S PROVE P(x)` the meaning of
`\A x \in S : P(x)`, with `x` a brand-new identifier. §§7.3 and 7.5.3 keep
domain formulas usable under `USE ONLY`. tlapm at the pinned commit does the
same: `use_assertion` adds the assertion as a visible fact for the step's
proof, and `prove_assertion` adds the declaration with its domain for the
following steps (`Suffices` in `Proof.Gen`). Its `Forget`, which implements
`ONLY`, hides facts but not declaration domains.
[TLA+ Version 2, §4.2](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=8) ·
[TLA+ Version 2, §7.3](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=26) ·
[TLA+ Version 2, §7.4.4](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=28) ·
[tlapm `Proof.Gen`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L200)

The profile admits an unnamed `<n> SUFFICES ASSUME NEW x \in S PROVE P`, or
`NEW CONSTANT x \in S`, with no other hypothesis. The current goal can have
any admitted form.

- **Scope.** The projection adds a constant named `new:k`, which source
  cannot name. It also adds three expression definitions: the assertion
  `\A x \in S : P`, the domain formula `new:k \in S` and the reduced goal
  `LET x == new:k IN P`. Every expression of the rest of the block, including
  subproofs, `WITNESS` formulas and nested `SUFFICES` steps, is projected
  inside `LET x == new:k`. The resolver therefore resolves `x` to that
  constant there and nowhere else. Using `x` in the step's own proof, in `S`,
  after the enclosing block or in a later theorem fails with `unknownName`.
  As in SANY, a `NEW` name that is already declared, or that `P` or a later
  step binds again, fails with `conflictingName`. `S` and `P` must lower at
  constant level.
- **Contexts.** The step's proof proves the current goal. It has the
  further local hypothesis `\A x \in S : P`, listed in its usable facts as
  `FactRef.sufficient`. That fact is dropped by `ONLY` and does not reach the
  rest of the block. The rest of the block proves the reduced goal with the
  further local hypothesis `new:k \in S`, listed as `FactRef.domain` in every
  leaf in its scope, under `ONLY` as well. The exact checks consult domain
  formulas only when a leaf has no other usable fact, and then try each.
  Certified steps before the `SUFFICES` stay citable after it, through
  `ExactCertificate.weaken`.
- **Rule.** `ExactCertificate.suffices` requires:
  - the lowered assertion to be `\A` with slot `s`, domain `S` and body `P`;
  - the lowered domain formula to be `c \in S` for a rigid declaration `c`,
    with the same `S`;
  - `instantiatesAt s c` to accept the reduced goal against `P`;
  - `freshIn c` to hold for the assertion, every preceding module assumption
    and every local hypothesis of the enclosing context.

  `freshIn` covers declarations, witnesses, literals, prime, equality,
  membership, negation, connectives, junctions, `IF`, enumerations, set
  filters and images, `CHOOSE` and `\A`/`\E`. It fails on anything else, for
  example a `CASE` assumption, which leaves the step unresolved. Soundness
  does not depend on how the constant was projected. For a valuation that
  satisfies the context and any `v \in S`, the proof updates the value of
  `c` to `v`. Freshness keeps the context, `S` and `P` unchanged. The reduced
  certificate then gives the instance, and `instantiatesAt` turns it into
  `P` at `v`. This proves the assertion, and the justification certificate
  proves the goal. The axioms are still `propext`, `Classical.choice` and
  `Quot.sound`.
- **Limits.** A named step with anything but one bounded `NEW` (below), an
  unbounded `NEW x`, `NEW` beside other hypotheses and `NEW VARIABLE` fail
  with `unsupportedSuffices`. Several bounded `NEW`s in an unnamed step, and
  one or more bounded `NEW`s followed by formula assumptions, are read below. A goal that the assertion
  does not match exactly stays unresolved, as do leaves with several usable
  facts and no rule.

In `Positive`, `OBVIOUS` proves `\A x \in D : x \in D` from the usable
assertion, and QED proves `x \in D` from the domain formula. `DomainGuard`
stays unresolved, because the domain formula is `x \in D`, not `x \in E`.

```tla
---- MODULE Suffices ----
CONSTANT D, E
THEOREM Positive == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  OBVIOUS
<1> QED OBVIOUS
THEOREM DomainGuard == \A x \in D : x \in E
<1> SUFFICES ASSUME NEW x \in D PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
====
```

### Named SUFFICES ASSUME NEW steps

`prepare` also admits a named `<n>l. SUFFICES ASSUME NEW x \in S PROVE P`
with one bounded `NEW` and no other assumption. Its label was audited against
pinned tlapm `290e5f01` (accepted archive `9483aa49…`) on each side of the
step separately, without reading it from the formula-assumption steps:
`tests/semantics/tla-named-suffices-new/check.py` compares 21 sources.

| Where | `x` | `<n>l` denotes | uncited | under `ONLY` | `HIDE <n>l` |
|---|---|---|---|---|---|
| step's proof, and blocks nested in it | not declared | the sequent `ASSUME NEW x \in S PROVE P` | usable | only if cited | rejected unless `USE`d first |
| rest of the block, and blocks nested in it | declared, `NEW CONSTANT x \in S` | `TRUE` | — | domain kept | rejected unless `USE`d first |
| after the enclosing block | `not found` | `not found` | — | — | — |

So the label only adds a citation of the assertion in the step's proof; the
obligations of both parts are the unnamed step's. In the rest of the block
tlapm's `<n>l` is the conjunction of the step's ordinary assumptions, of which
there are none (`assumed_facts` in `Proof.Gen.prove_assertion`): `TRUE`, not
the domain formula, which stays a declaration.

- **Scope.** The projection is the unnamed step's, and the label joins the
  block's labels, so reusing it fails with `duplicateStepLabel` (tlapm accepts
  a reused label and renames the later step; the front end keeps refusing it).
  In the step's proof, and the blocks nested in it, `<n>l` cites the
  assertion as `FactRef.sufficient`, which is also usable uncited and which
  `ONLY` drops unless `<n>l` is cited. `HIDE <n>l` there fails with
  `unsupportedCitation`, also after a `USE <n>l`, which tlapm accepts; a
  `USE <n>l` changes nothing, since the assertion is already usable. After
  the step, and in the blocks nested there, every citation, `USE` or `HIDE` of
  `<n>l` fails with `vacuousStepCitation`: the front end has no fact for
  `TRUE` and does not read the name as the domain formula. After the
  enclosing block `<n>l` fails with `stepNotInScope` and `x` with
  `unknownName`.
- **Rule.** The step resolves to the unnamed step's `FormulaProof.suffices`,
  so `ExactCertificate.suffices`, with its `freshIn` and `instantiatesAt`
  checks, certifies it unchanged. There is no new rule, certificate or axiom.
- **Limits.** The lowering profiles keep refusing the named step:
  `prepareProofWith` fails with `unsupportedSuffices`, since a profile's steps
  declare no constants (and the integer profile has no quantifiers for the
  assertion). Every refusal above rejects a source tlapm accepts or one it
  rejects; none certifies a leaf tlapm would not see.

`namedNewSteps` in `ProofFrontEnd/Examples.lean` certifies cited, uncited and
nested justifications, a renamed binder (`NEW z` for a goal bound by `x`, with
`x` bound again inside `P`), the domain under `ONLY` in the rest of the block
and a nested `<2>s`. It refuses to certify `ONLY` without `<n>l`, another
domain, another reduced goal and a missing justification, and rejects each
leakage and capture case above.

```tla
---- MODULE NamedSuffices ----
CONSTANT D
THEOREM Binder == \A x \in D : \E y \in D : y \in D
<1>s. SUFFICES ASSUME NEW z \in D PROVE \E x \in D : x \in D
  BY ONLY <1>s
<1> WITNESS z \in D
<1> QED OBVIOUS
====
```

### SUFFICES ASSUME NEW steps with several NEWs

`prepare` also admits an unnamed
`SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P` with `k ≥ 2` bounded
`NEW` constants and no other assumption. A later domain may mention an
earlier `xᵢ`. Its scope was audited against pinned tlapm `290e5f01`
(accepted archive `9483aa49…`) without reading it from the one-`NEW` step:
`tests/semantics/tla-suffices-new-telescope/check.py` compares 22 sources.

| Where | `x₁, …, xₖ` | the step's sequent | under `ONLY` |
|---|---|---|---|
| step's proof, and blocks nested in it | not declared (`not found`) | usable uncited | dropped |
| rest of the block, and blocks nested in it | declared in source order, `NEW CONSTANT y \in F(x)` at the earlier `x` | — | every domain kept |
| after the enclosing block | `not found` | — | — |

A domain that mentions a later `NEW` is rejected by tlapm (`not found`) and
by the front end (`unknownName`).

- **Desugaring.** The assertion is `\A x₁ \in S₁ : … \A xₖ \in Sₖ : P`,
  nested in source order (`FactRef.sufficient`, usable in the step's proof
  except under `ONLY`). The projection (`sufficesNewUnits`, with no
  assumption) reads the step as
  `SUFFICES ASSUME NEW x₁ \in S₁ PROVE \A x₂ \in S₂ : … P` followed, for each
  later `xᵢ`, by its declaration on the goal `\A xᵢ \in Sᵢ : …`
  (`ProofPlan.declare`, `FormulaProof.declare`). Each `xᵢ` gets its own
  generated constant, which source cannot name, and is bound by a `LET` only
  in the later domain formulas, the later reduced goals and the rest of the
  block. Declarations are never merged or reordered.
- **Rule.** The certificate nests `ExactCertificate.suffices`, one per `NEW`:
  the first on the step's own justification, each later one on the previous
  reduced goal as its assertion, as for `TAKE`. Each has its own `freshIn`
  check (the constant is absent from the assertion, the module assumptions
  and the hypotheses, which include the earlier domain formulas) and its own
  `instantiatesAt` check. There is no new rule, certificate or axiom.
- **Keys.** `x₁`'s domain formula keeps the one-`NEW` key,
  `FactRef.domain` at the assertion's unit; each later one is
  `FactRef.domain` at its own domain formula's unit. They are declaration
  domains, usable in source order in the rest of the block and kept by
  `ONLY`.
- **Refusals.** tlapm accepts two `NEW`s of one name, a `NEW` of a name in
  scope and a `P` that rebinds an `xᵢ`, renaming the shadowing binder (`x_1`,
  `C_1`, `y_1`). The front end refuses each with `conflictingName`, as for one
  `NEW`. The backends also prove a justification whose sequent lists the
  declarations in the other order; the exact checker leaves it unresolved,
  since the assertion is not the goal.
- **Limits.** A named step with several `NEW`s, an unbounded `NEW`, a
  `NEW VARIABLE` or a `NEW` after a formula assumption fails with
  `unsupportedSuffices` (`NEW`s followed by formulas are read below). The lowering profiles refuse the step as they refuse
  the one-`NEW` step (`unsupportedStep` under `prepareProofWith`): their steps
  declare no constants.

`telescopeSteps` in `ProofFrontEnd/Examples.lean` certifies independent and
dependent domains, three `NEW`s, renamed binders, a `WITNESS` of the later
constant, a nested justification, both domains under `ONLY` in the rest of the
block and in a block nested in it, and the step inside a subproof. It leaves
the swapped declarations, one `NEW` for a two-binder goal, `ONLY` in the
justification, a missing proof on either side, another domain and another
reduced goal unresolved, and rejects each leakage and capture case above.

```tla
---- MODULE SufficesTelescope ----
CONSTANT D
THEOREM Dependent == \A x \in D : \A y \in x : y \in x
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x PROVE y \in x
  OBVIOUS
<1> QED OBVIOUS
====
```

### SUFFICES ASSUME NEW steps with formula assumptions

`prepare` also admits an unnamed `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`
with one bounded `NEW` constant followed by `k ≥ 1` ordinary formula
assumptions, which may mention `x`. Its scope was audited against pinned tlapm
`290e5f01` (accepted archive `9483aa49…`) on its own terms, not read from the
one-`NEW` step or the step without `NEW`:
`tests/semantics/tla-suffices-new-assumptions/check.py` compares 26 sources.

| Where | `x` | the step's sequent | each `Hᵢ` | under `ONLY` |
|---|---|---|---|---|
| step's proof, and blocks nested in it | not declared (`not found`) | usable uncited | not a fact | sequent dropped |
| rest of the block, and blocks nested in it | `NEW CONSTANT x \in S` | — | its own fact, in source order | domain kept, every `Hᵢ` dropped |
| after the enclosing block, later sibling or theorem | `not found` | — | not a fact | — |

- **Desugaring.** The assertion is `\A x \in S : H₁ => (H₂ => … (Hₖ => F))`
  (`FactRef.sufficient`, usable in the step's proof except under `ONLY`).
  The projection (`sufficesNewUnits`, with one `NEW`) reads the step as
  `SUFFICES ASSUME NEW x \in S PROVE H₁ => (… => F)` followed by one
  introduction per assumption, in source order, on the goal
  `Hᵢ => (… => F)` (`ProofPlan.assume`, `FormulaProof.assume`). `x` gets a
  generated constant, which source cannot name, bound by a `LET` only in the
  domain formula, the assumptions, the reduced goals and the rest of the
  block.
- **Rule.** The certificate is `ExactCertificate.suffices` for `x`, with its
  `freshIn` and `instantiatesAt` checks, around one `ExactCertificate.have`
  per `Hᵢ`, whose implicit proof of `Hᵢ` is the hypothesis `Hᵢ` itself. As
  for `HAVE`, each `Hᵢ` must be Boolean-valued, and the separately lowered
  `Hᵢ` and reduced goal must be the parts of the goal up to binder slots.
  There is no new rule, certificate or axiom. Unlike the step without `NEW`,
  whose sequent is a rule, here the sequent is read as that formula: the
  backends prove it from the sequent, and the certificate proves it from the
  rest of the block, so a leaf of the justification can only match it.
- **Keys.** The domain formula keeps the one-`NEW` key, `FactRef.domain` at
  the assertion's unit, kept by `ONLY`. Each `Hᵢ` is `FactRef.component` at
  its own projected unit: distinct within and across steps, dropped by `ONLY`,
  named by no citation. The exact checker reads it as the local hypothesis
  `componentLabel unit`. A leaf can use one such fact; a leaf with two usable
  assumptions has several usable facts and no rule, as elsewhere.
- **Refusals.** tlapm accepts a `NEW` of a name in scope and an `Hᵢ` or `F`
  that rebinds `x`, renaming the shadowing binder (`C_1`, `x_1`); the front
  end refuses each with `conflictingName`. It also accepts an assumption
  before the `NEW` (`ASSUME G(C), NEW x \in D PROVE F(x)`); the front end
  refuses it with `unsupportedSuffices`, since only the order `NEW`, then
  formulas, is modelled. An assumption that mentions a later `NEW` is
  rejected by tlapm (`not found`) and refused by the front end
  (`unsupportedSuffices`). The backends also prove a conjoined assertion
  `\A x \in S : H₁ /\ H₂ => F`; the exact checker leaves it unresolved, since
  the assertion is not the goal.
- **Limits.** A named step, an unbounded `NEW`, a `NEW VARIABLE` and a
  `NEW` after a formula fail with `unsupportedSuffices`. Several `NEW`s
  followed by formulas are read below. The lowering profiles refuse the step with
  `unsupportedSuffices`, as before: their steps declare no constants.

`assumingSteps` in `ProofFrontEnd/Examples.lean` certifies a continuation
that needs its assumption (`Needed` proves `Same(x)` from `x = C` with `Same`
unfolded; `Witnessed` proves its `WITNESS` domain and instance from
`x \in E`), two assumptions, the domain under `ONLY`, a nested justification
and continuation, and the step inside a subproof. It leaves unresolved:
`ONLY` dropping the needed assumption, `ONLY` in the justification, the goal
with `Same` folded, the step without its assumption, a conjoined or reordered
assertion, a leaf with both assumptions usable, a non-Boolean assumption, a
missing proof on either side and another conclusion. It pins the usable facts
on each side and rejects each leakage and capture case above. Making the
checker's `assume` case fail, or its `component` fact lookup return nothing,
breaks the certification guard.

```tla
---- MODULE SufficesAssuming ----
CONSTANT C, D
Same(a) == a = C
THEOREM Needed == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  OBVIOUS
<1> QED BY DEF Same
====
```

### SUFFICES ASSUME NEW steps with several NEWs and formula assumptions

`prepare` also admits an unnamed
`SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₘ \in Sₘ, H₁, …, Hₖ PROVE F` with
`m ≥ 2` bounded `NEW` constants followed by `k ≥ 1` ordinary formula
assumptions. A later domain may mention an earlier `xᵢ`, and each `Hⱼ` and `F`
may mention all of them. The two sections above are its edges (`k = 0` and
`m = 1`), and one projection reads all three; the combination was audited
against pinned tlapm `290e5f01` (accepted archive `9483aa49…`) on its own
terms, with a dependent domain `NEW y \in F(x)` and an assumption `G(x, y)`
that mentions both constants:
`tests/semantics/tla-suffices-new-mixed/check.py` compares 30 sources.

| Where | `x₁, …, xₘ` | the step's sequent | each `Hⱼ` | under `ONLY` |
|---|---|---|---|---|
| step's proof, and blocks nested in it | not declared (`not found`) | usable uncited | not a fact | sequent dropped |
| rest of the block, and blocks nested in it | declared in source order, `NEW CONSTANT y \in F(x)` at the earlier `x` | — | its own fact, in source order | every domain kept, every `Hⱼ` dropped |
| after the enclosing block, later sibling or theorem | `not found` | — | not a fact | — |

- **Desugaring.** The assertion is
  `\A x₁ \in S₁ : … \A xₘ \in Sₘ : H₁ => (… => (Hₖ => F))`
  (`FactRef.sufficient`). The projection (`sufficesNewUnits`) reads the step
  as `SUFFICES ASSUME NEW x₁ \in S₁ PROVE \A x₂ \in S₂ : … (H₁ => … F)`,
  one declaration per later `xᵢ` (`ProofPlan.declare`) and then one
  introduction per `Hⱼ` (`ProofPlan.assume`), in source order. Its units are
  those of the telescope for the declarations, followed by those of the
  assumptions, so with `k = 0` or `m = 1` it produces the units, keys and
  obligations of the two sections above, unit for unit.
- **Rule.** Nested `ExactCertificate.suffices`, one per `NEW`, each with its
  own `freshIn` and `instantiatesAt` checks, around one
  `ExactCertificate.have` per `Hⱼ` whose implicit proof is the hypothesis
  itself. The checker's `declare` and `assume` cases are unchanged; there is
  no new rule, certificate or axiom.
- **Keys.** The domain formulas keep the telescope keys (`FactRef.domain`),
  kept by `ONLY`; each `Hⱼ` is `FactRef.component` at its own unit, dropped by
  `ONLY`. In the rest of the block the assumptions come first, then the
  domains, as for one `NEW`.
- **Refusals.** tlapm accepts two `NEW`s of one name, a `NEW` of a name in
  scope and an assumption that rebinds a `NEW` (`x_1`, `C_1`, `y_1`); the front
  end refuses each with `conflictingName`. tlapm rejects a domain that mentions
  a later `NEW` (the binders exchanged); so does the front end
  (`unknownName`). The backends prove the exchanged sequent against the
  theorem with its quantifiers in the other order; the exact checker leaves
  it unresolved. tlapm accepts a `NEW` after an assumption and an assumption
  before every `NEW`; the front end refuses both with `unsupportedSuffices`.
- **Limits.** Named, interleaved, operator-level (`NEW F(_)`), unbounded,
  `NEW VARIABLE` and integer-profile forms are not read: they fail with
  `unsupportedSuffices`, and the lowering profiles refuse the step as they
  refuse the one-`NEW` step with assumptions.

`mixedSteps` in `ProofFrontEnd/Examples.lean` certifies `Needed`, which needs
both the dependent declaration and the assumption: `<1>a. y \in x BY ONLY DEF
Dom` uses the later domain formula at the earlier constant alone, and `QED`
proves `Rel(y, x)` from `y = x`. It also certifies a `WITNESS` from the
assumption, two assumptions, three `NEW`s, both domains under `ONLY`, a
nested justification and continuation, the step inside a subproof, and the
same theorem through two nested steps. It leaves unresolved `ONLY` dropping
the needed assumption, `ONLY` in the justification, the folded goal, the
step without its formula, with an independent domain or with exchanged
binders, a leaf with both assumptions usable and a missing proof on either
side. It pins the usable facts on each side and rejects each leakage,
forward-binder, capture and interleaving case above.

```tla
---- MODULE SufficesMixed ----
CONSTANT D
Dom == D
Rel(a, b) == a = b
THEOREM Needed == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  OBVIOUS
<1>a. y \in x
  BY ONLY DEF Dom
<1> QED BY DEF Rel
====
```

## SUFFICES formula steps

TLA+2 §7.4.4 gives `σ SUFFICES A` the same start for a formula `A` as for an
`ASSUME … PROVE`: at the beginning of the step's proof, `A` is added to the
known and usable facts, and that proof must prove the current goal `G`.
After the step and its proof, a formula `A` becomes the current goal. Nothing
else changes: `A` is not a fact there, and the facts usable before the step
stay usable. tlapm at the pinned commit does the same (`Suffices` in
`Proof.Gen`). `use_assertion ~suffices:true` adds the assertion as a visible
fact for the step's proof, named or not. `prove_assertion ~suffices:true` makes
it the goal of the following steps, from the context before the step, adding
only the assumptions of an `ASSUME … PROVE`, of which a formula has none. The
parser reads `SUFFICES` followed by a sequent (`PreSuffices` in
`Proof.Parser`), so a formula is the sequent with no assumptions.
[TLA+ Version 2, §7.4.4](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=28) ·
[tlapm `Proof.Gen`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L200) ·
[tlapm `Proof.Parser`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_parser.ml#L341)

The profile admits an unnamed `<n> SUFFICES F` for a formula `F`, on any
admitted current goal.

- **Scope.** The projection adds `F` as a generated expression definition,
  with the `NEW`, `TAKE` and `PICK` constants in scope. `F` is resolved where
  the step is written. An undeclared name fails with `unknownName`, and `F`
  must lower at constant level.
- **Contexts.** The step's proof proves the current goal with the further
  local hypothesis `F`, listed in its usable facts as `FactRef.sufficient`
  after the facts that were already usable. As for the assertion of
  `SUFFICES ASSUME NEW`, `BY ONLY` and `USE ONLY` drop it, and an unnamed step
  cannot be cited to bring it back. The rest of the block proves `F` with the
  local hypotheses, usable facts and certified steps it had before the step,
  and without `F`. Neither `F` nor the old goal is a fact there. `F` does not
  reach the enclosing block either: a child proof's facts end with the child.
  Branches of earlier `CASE` steps, which were proved for the old goal, are
  dropped.
- **Rule.** `ExactCertificate.cut` takes a certificate of the goal under the
  local hypotheses followed by `F`, and a certificate of `F` under the local
  hypotheses alone. For a valuation that satisfies the context, the second
  certificate makes `F` true, which completes the context of the first, which
  gives the goal. `F` is never a hypothesis of the obligation or of the
  certificate that proves it. The rule needs no freshness, Boolean or shape
  condition. The axioms are still `propext`, `Classical.choice` and
  `Quot.sound`.
- **Limits.** A named `SUFFICES F` and the other `SUFFICES` forms that
  [SUFFICES ASSUME NEW steps](#suffices-assume-new-steps) and
  [SUFFICES sequent steps](#suffices-sequent-steps) do not admit fail with
  `unsupportedSuffices`. In TLAPS a
  named step's assertion is also usable in its proof, but its name denotes the
  step later (§7.6.2), which this profile does not model. The integer lowering
  profile (`prepareProofWith`) reads a named `SUFFICES F`, with its name scoped
  to the step's proof
  ([named `SUFFICES F`](tla-alethe.md#named-suffices)), and a named
  `SUFFICES ASSUME H₁, …, Hₖ PROVE F` with ordinary assumptions, whose name denotes the
  sequent in the step's proof and the conjunction of the assumptions (`H` for one) after it
  ([named `SUFFICES ASSUME`](tla-alethe.md#named-sequent-suffices),
  [several assumptions](tla-alethe.md#sequent-assumptions)). Leaves with several
  usable facts and no rule stay unresolved, as elsewhere.

In `Cut`, the step's proof applies the certified rule `Rule`, whose premise
`C = 1` is the usable `F`, and QED proves `C = 1` from `A`. `Only` drops `F`
with `BY ONLY` and `NotAfter` tries to use `F` to prove itself. Both stay
unresolved.

```tla
---- MODULE SufficesFormula ----
CONSTANT C, D
ASSUME A == C = 1
ASSUME R == D = 2
THEOREM Rule == ASSUME H :: C = 1 PROVE D = 2 BY ONLY R
THEOREM Cut == D = 2
<1> SUFFICES C = 1 BY Rule
<1> QED BY A
THEOREM Only == D = 2
<1> SUFFICES C = 1 BY ONLY Rule
<1> QED BY A
THEOREM NotAfter == D = 2
<1> SUFFICES C = 1 BY Rule
<1> QED OBVIOUS
====
```

## SUFFICES sequent steps

TLA+2 §7.4.4 lets `σ SUFFICES A` take an `ASSUME … PROVE` for `A`. At the
start of the step's proof, `A` is added to the known and usable facts, and
that proof must prove the current goal. After the step and its proof, the
assertions among `A`'s assumptions are known, and usable iff the step is not
named, and `A`'s `PROVE` formula becomes the current goal. §7.4.1 says the
same of an assumption of an unnamed `ASSUME … PROVE` step. tlapm at the
pinned commit does the same (`Suffices` in `Proof.Gen`). `use_assertion
~suffices:true` adds the whole sequent, built by `exprify`, as a `Visible`
fact for the step's proof. `prove_assertion ~suffices:true` starts from the
context before the step, appends the sequent's assumptions, `Visible` for an
unnamed step and `Hidden` for a named one, and makes the `PROVE` formula the
goal.
[TLA+ Version 2, §7.4.1](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=26) ·
[TLA+ Version 2, §7.4.4](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=28) ·
[tlapm `Proof.Gen`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L200)

The profile admits an unnamed `<n> SUFFICES ASSUME H PROVE F` with one
unlabelled formula assumption `H`, on any admitted current goal.

- **Scope.** The projection adds `H` and `F` as generated expression
  definitions, with the `NEW`, `TAKE` and `PICK` constants in scope. Both are
  resolved where the step is written, and both must lower at constant level.
- **Step's proof.** It proves the current goal in the unchanged context. The
  sequent is listed in its usable facts as `FactRef.sufficient` after the
  facts that were already usable, with `F` as its conclusion and `H` as its
  premise. `BY ONLY` and `USE ONLY` drop it, and an unnamed step cannot be
  cited. The sequent is never a local hypothesis. Its only use is at a leaf
  whose goal is `F`, in the folded views and in the expanded terms, where one
  further usable fact gives `H`. That fact is checked as a leaf with only
  that fact, so it can be a module assumption, a local hypothesis, a certified
  step, a domain formula or a certified theorem. A leaf that would need the
  sequent as an unconditional `F`, or `H` itself, stays unresolved.
- **Rest of the block.** It proves `F` with the further local hypothesis `H`,
  listed in its usable facts as `FactRef.assumed` and dropped by `ONLY`.
  Certified steps from before the step stay citable. The sequent is not usable
  there, and branches of earlier `CASE` steps are dropped. `H` ends with the
  block, so it does not reach the enclosing block.
- **Rule.** The rest of the block is checked first and gives a certificate of
  `F` under the step's local hypotheses followed by `H`. A leaf of the step's
  proof that applies the sequent builds `ExactCertificate.cut` on `H`: the
  certificate of `H` from the further fact, and that rest-of-block
  certificate, moved by `ExactCertificate.weaken` to the leaf's local
  hypotheses followed by `H`. The step's local hypotheses are contained in the
  leaf's, because nested steps only add hypotheses. No certificate constructor
  or soundness case is new, and the sequent is never read as the formula
  `H => F`. The axioms of `checkExact_sound` and of `Context.checkExact` are
  still `propext`, `Classical.choice` and `Quot.sound`.
- **Limits.** A named step, a labelled assumption, several assumptions,
  `NEW` together with a formula (except one unnamed bounded `NEW` followed
  by formulas, read in
  [its own section](#suffices-assume-new-steps-with-formula-assumptions)),
  and nested or boxed sequents fail with
  `unsupportedSuffices` or, for a label, `unsupportedLabel`. In TLAPS a named
  step's assumptions are hidden after the step, and its name then cites them
  (§7.6.2), which this profile does not model. A leaf can apply the
  sequent only with one fact for `H`, and leaves with several usable facts and
  no rule stay unresolved, as elsewhere. The integer lowering profile
  (`prepareProofWith`) reads an unnamed step with several ordinary assumptions,
  each its own fact in the rest of the block under its own key
  (`FactRef.component`, the assumption's projected unit;
  [component facts](tla-alethe.md#sequent-components)). `prepare` still
  refuses it, and the exact checker certifies nothing from a component.

In `Discharge`, the step's proof applies the sequent with `A` for `C = 1`, and
QED applies `Rule` with `H` for its premise. `Unconditional` tries to prove
`D = 2` from the sequent alone, `PremiseInProof` tries to use `H` in the
step's proof, and `NotAfter` tries to use the sequent after the step. All three
stay unresolved.

```tla
---- MODULE SufficesSequent ----
CONSTANT C, D
ASSUME A == C = 1
ASSUME R == D = 2
THEOREM Rule == ASSUME H :: C = 1 PROVE D = 2 BY ONLY R
THEOREM Discharge == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED BY Rule
THEOREM Unconditional == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 OBVIOUS
<1> QED BY Rule
THEOREM PremiseInProof == C = 1
<1> SUFFICES ASSUME C = 1 PROVE C = 1 OBVIOUS
<1> QED OBVIOUS
THEOREM NotAfter == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED OBVIOUS
====
```

## TAKE steps

TLA+2 §7.5.5 makes `TAKE τ` equivalent to `SUFFICES ASSUME NEW CONSTANT τ
PROVE G`, whose proof may use only the domain formulas, when the current goal
is obviously equivalent to `\A τ : G`. The bound identifiers become
declarations for the rest of the block, and their domain formulas become known
and usable there. tlapm at the pinned commit rewrites the step this way
(`Take` in `Proof.Simplify`). For a goal `\A y \in T : P` and
`TAKE x \in S`, it adds no obligation when `S` and `T` are the same
expression, up to bound-variable names. Otherwise its `BY ONLY` proof must
also prove the generated `T \subseteq S`. That is the sound direction: every
element of the goal's domain must lie in the declared domain. A bounded
`TAKE` on an unbounded goal, the reverse, and a goal that is not universal
make the step fail.
[TLA+ Version 2, §7.5.5](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=31) ·
[tlapm `Proof.Simplify`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L224-L311)

The profile admits an unnamed `<n> TAKE x \in S` with one identifier when
the current goal is written `\A y \in T : P` with one bound identifier.
`S` must be the goal's own domain.

- **Scope.** As for `SUFFICES`, the projection adds a constant `new:k` that
  source cannot name, the domain formula `new:k \in S` and the reduced goal
  `LET y == new:k IN P`. The reduced goal keeps the goal's bound name, so `x`
  can rename `y`, and a binder `x` inside `P` is not captured. The rest of the
  block, including subproofs, `WITNESS` formulas and nested `SUFFICES` and
  `TAKE` steps, is projected inside `LET x == new:k`. A further projected
  expression `LET x == new:k IN x` resolves `x` there even when only QED
  follows. Using `x` before the step, in `S`, after the enclosing block or in
  a later theorem fails with `unknownName`. As in SANY, an `x` that is
  already declared, including by an enclosing `NEW` or `TAKE`, or that a
  later step binds again, fails with `conflictingName`. `S` must lower at
  constant level.
- **Contexts.** The rest of the block proves the reduced goal with the
  further local hypothesis `new:k \in S`. It is listed as `FactRef.domain`
  in every leaf in its scope, under `ONLY` as well. Certified steps before the
  `TAKE` stay citable after it.
- **Rule.** `FormulaProof.take` builds `ExactCertificate.suffices` with the
  current goal as the assertion. The step's own justification is the
  hypothesis that holds that assertion. The checker also requires the folded
  views of the goal and the domain formula to have the same domain, with only
  the usable definitions unfolded. The rule's conditions then hold: the
  lowered goal is `\A` over `T`, the domain formula is `c \in T` for the
  fresh constant `c`, the reduced goal is the instance of `P` at `c`, and
  `c` is fresh in the goal, the module assumptions and the local hypotheses.
  No new soundness proof is needed, and the axioms are unchanged.
- **Limits.** Another domain, a smaller one or a larger one stays
  unresolved, because the profile checks no subset relation. A named
  `TAKE`, several identifiers, several groups, an unbounded `TAKE` or goal,
  and a goal that is not written as one bounded `\A`, including a goal
  named by a definition, fail with `unsupportedTake`. After a `TAKE` that
  renames `y` to `x`, the current goal is `LET y == x IN P` in source form.
  A later `TAKE` or `WITNESS` on it is therefore rejected.

`Positive` certifies. `Smaller` stays unresolved even though its reduced
goal `x \in {1}` follows from the domain formula `x \in {1}`. Treating
`{1}` as the goal's domain `D` would be unsound.

```tla
---- MODULE Take ----
CONSTANT D
THEOREM Positive == \A x \in D : x \in D
<1> TAKE x \in D
<1> QED OBVIOUS
THEOREM Smaller == \A x \in D : x \in {1}
<1> TAKE x \in {1}
<1> QED OBVIOUS
====
```

## PICK steps

TLA+2 §7.4.5 gives `PICK x \in S : P` the syntax of a step asserting
`\E x \in S : P`. Its proof starts in the state before the step and proves
that existential, so `x` is not declared there. After the proof, `x` is a
declared constant, its domain formula `x \in S` is known and usable, and the
body `P` is known, and usable when the step is unnamed. The current goal does
not change. The guide translates the step into an assertion of the existential
followed by `SUFFICES ASSUME NEW x \in S, P PROVE G`. tlapm at the pinned
commit does the same (`Pick` in `Proof.Simplify`): it asserts the existential
with the step's proof, under a fresh hidden step name, then adds a `SUFFICES`
whose own proof is omitted. Its hypotheses are the bounded declaration and the
body as a visible fact. The existential is therefore not usable after the
step.
[TLA+ Version 2, §7.4.5](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=28) ·
[tlapm `Proof.Simplify`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L431-L458)

The profile admits an unnamed `<n> PICK x \in S : P` with one bounded
identifier. The current goal can have any admitted form.

- **Scope.** The projection adds a constant named `new:k`, which source
  cannot name, and three expression definitions: the existential
  `\E x \in S : P`, the domain formula `new:k \in S` and the instance
  `LET x == new:k IN P`. The step's proof is projected outside the scope of
  `x`, where `x` is bound only by the existential. Its goal is the
  existential, so it can use `WITNESS`. Every expression of the rest of the
  block, including subproofs and nested steps, is projected inside
  `LET x == new:k`. Using `x` in the step's proof, before the step, in `S`,
  after the enclosing block or in a later theorem fails with `unknownName`.
  As in SANY, an `x` that is already declared, including by an enclosing
  `NEW`, `TAKE` or `PICK`, or that `P` or a later step binds again, fails with
  `conflictingName`. `S` and `P` must lower at constant level.
- **Contexts.** The step's proof proves the existential in the current
  context, with the current usable facts. The rest of the block proves the
  current goal with two further local hypotheses: `new:k \in S`, listed as
  `FactRef.domain` in every leaf in its scope, under `ONLY` as well, and the
  instance, listed as `FactRef.picked`. `BY ONLY` and `USE ONLY` drop the
  instance. Source cannot name it, so it cannot be cited or hidden. Like
  domain formulas, it comes after the other usable facts, and the exact checks
  consult it only when a leaf has no other usable fact. It cannot discharge a
  premise of a cited rule. The existential does not become usable. Certified
  steps before the `PICK` stay citable after it.
- **Rule.** `ExactCertificate.pick` requires:
  - the lowered existential to be `\E` with slot `s`, domain `S` and body `P`;
  - the lowered domain formula to be `c \in S` for a rigid declaration `c`,
    with the same `S`;
  - `instantiatesAt s c` to accept the instance against `P`;
  - `booleanValued P`, so that `P` denotes a Boolean value;
  - `freshIn c` to hold for the existential, the current goal, every
    preceding module assumption and every local hypothesis of the enclosing
    context.

  `booleanValued` covers Boolean literals, equality, membership and `\A`/`\E`,
  closed under negation, binary connectives and junction lists. It is needed
  because the existential only says that `P` *holds* at some element, while a
  hypothesis must evaluate to the true value. Under the data semantics a
  non-Boolean value such as a declared constant can hold without being the
  true value. For a valuation that satisfies the context, the justification
  certificate gives some `v \in S` at which `P` holds. The proof updates the
  value of `c` to `v`. Freshness keeps the context, the goal, `S` and `P`
  unchanged, so `c \in S` holds, and `instantiatesAt` with `booleanValued`
  makes the instance true. The rest certificate then gives the goal at the
  updated valuation, and freshness of the goal brings it back. This is a
  checked existential elimination, with no assumed fact and no global
  constant. The axioms are still `propext`, `Classical.choice` and
  `Quot.sound`.
- **Limits.** A named `PICK`, an unbounded `PICK x : P`, several identifiers,
  several groups and a tuple fail with `unsupportedPick`. The existential is
  not usable after the step, and the instance is not usable as a rule premise.
  A body outside `booleanValued`, a goal or context outside the `freshIn`
  fragment, and leaves with several usable facts and no rule stay unresolved.
  After `PICK x`, a `WITNESS x \in S` on a goal whose own bound name is `x`
  projects `LET x == x IN …` inside the scope of `x`, and is rejected with
  `conflictingName`.

In `Vacuous`, `H` proves the existential and QED uses the instance `C = 1`.
In `Witnessed`, the step's proof uses `WITNESS 1 \in D`, and after the step,
`WITNESS x \in D` uses the domain formula and the instance. `Missing` has no
proof of the existential and stays unresolved, and so does `OtherDomain`, whose
hypothesis is about `E`, not `D`.

```tla
---- MODULE Pick ----
CONSTANT C, D, E
THEOREM Vacuous == ASSUME H :: \E x \in D : C = 1 PROVE C = 1
<1> PICK x \in D : C = 1
  BY Vacuous!H
<1> QED OBVIOUS
THEOREM Witnessed == ASSUME H :: 1 \in D, K :: 1 = C PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  <2> USE Witnessed!H
  <2> WITNESS 1 \in D
  <2> QED BY ONLY Witnessed!K
<1> WITNESS x \in D
<1> QED OBVIOUS
THEOREM Missing == ASSUME H :: \E x \in D : C = 1 PROVE C = 1
<1> PICK x \in D : C = 1
<1> QED OBVIOUS
THEOREM OtherDomain == ASSUME H :: \E x \in E : x = C PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  BY OtherDomain!H
<1> WITNESS x \in D
<1> QED OBVIOUS
====
```

## HAVE steps

TLA+2 §7.5.4 lists `HAVE F` among the steps that take no proof. For it to be
correct, the current goal must be written `H => G`, and `H => F` must be an
obvious consequence of the known facts and usable definitions. The step is
then equivalent to `SUFFICES ASSUME F PROVE G` with a `BY ONLY` proof that may
use only `ASSUME F PROVE G`. In the rest of the block, `G` is the goal and `F`
is known, and usable because the step is unnamed. `H` is not added. tlapm at the
pinned commit generates the same `SUFFICES` (`Have` in `Proof.Simplify`). Its
own proof is `BY ONLY` the step fact, and a goal that is not an implication is
an error. The obligation that proof generates is `(F => G) => (H => G)`, which
holds when `F` follows from `H`, and also when `G` already follows from `H`.
[TLA+ Version 2, §7.5.4](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=30) ·
[tlapm `Proof.Simplify`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L192-L222)

The profile admits an unnamed `<n> HAVE F` whose current goal, after label
rewriting, is written as one `H => G`. The current goal is the theorem's goal,
a subproof's assertion or the goal left by an earlier step, such as `TAKE`.

- **Scope.** The projection adds `H`, `F` and `G` as generated expression
  definitions, with the `NEW`, `TAKE` and `PICK` constants in scope. `F` is
  resolved where the step is written. An undeclared name fails with
  `unknownName`, and `F` must lower at constant level. The rest of the block,
  including its subproofs, proves `G`. A step's facts end with its block, as
  for every other step, so a `HAVE` in a subproof does not reach the enclosing
  block.
- **Justification.** The implicit proof is a `BY ONLY` leaf for `F` under the
  further local hypothesis `H`. It lists `FactRef.antecedent` first, then the
  domain formulas in scope. The usable definitions stay usable. As with every
  leaf, the exact checks compare folded views and expanded terms. `F` must
  therefore be `H` itself, up to the usable definitions. Facts made usable by
  `USE` and the theorem's hypotheses are not usable there, as under tlapm's
  `BY ONLY`.
- **Contexts.** The rest of the block proves `G` with `F` as a further local
  hypothesis, listed as `FactRef.had` among the facts made usable by `USE`. It
  can be the single usable fact of a leaf, or cover a premise of a cited
  rule. `BY ONLY` and `USE ONLY` drop it. Source cannot name it, so it cannot be
  cited or hidden. `H` is not usable after the step. Certified steps before
  the `HAVE` stay citable after it.
- **Rule.** `ExactCertificate.have` combines the certificate of `F` from `H`
  with the certificate of `G` from `F`. It requires:
  - the current goal to be `.logic .implies left right`;
  - the separately lowered copies of `H` and `G` to pass `instantiatesAt` at
    the empty set against `left` and `right`, for a slot above every binder
    slot in either. Lowering numbers binder slots per definition, so `G`'s
    binders in `H => G` follow `H`'s, while the copy of `G` numbers them from
    zero. The check relates binders pairwise and the empty set is the value of
    every unbound witness, so each copy evaluates like its part of the goal;
  - `booleanValued left`.

  For a valuation that satisfies the context, `H` is the true or the false
  value. If it is true, the justification gives `F` and the rest gives `G`, so
  the implication is true. If it is false, the implication is true. Without
  `booleanValued`, a non-Boolean `H` would leave the implication to the
  interpretation. `F` is a local hypothesis only of the rest certificate,
  which the rule discharges with the justification. It is never a module
  assumption or a hypothesis of the enclosing context. The axioms are still
  `propext`, `Classical.choice` and `Quot.sound`.
- **Limits.** A named `HAVE`, a `HAVE` on a goal that is not written `H => G`
  (including a goal named by a definition and the goal `G` of an earlier
  `HAVE` when `G` is not itself an implication) fail with `unsupportedHave`.
  Only `prepareProofWith` projects a named `HAVE`, for a lowering profile
  (`ProfiledProof.namedHave`; see
  [the integer client](tla-alethe.md#lowering-profiles-of-the-shared-front-end));
  `prepare` and `prepareLeafWith` still refuse it.
  As in SANY, a proof attached to `HAVE` is a parse error. `F` must be `H` up to
  the usable definitions: the checker has no conjunction elimination or other
  inference, so `HAVE C = 0` on `C = 0 /\ D = 1 => G` stays unresolved. An `H`
  outside `booleanValued`, a `G` or `H` outside the `instantiatesAt` fragment,
  and leaves with several usable facts and no rule stay unresolved. `CASE`
  forms other than those in [CASE steps](#case-steps), `SUFFICES` other than `SUFFICES ASSUME NEW x \in S PROVE P` and unnamed `SUFFICES F`, `PICK` and
  `TAKE` forms other than those above, and `DEFINE` and `INSTANCE` steps stay
  outside the profile.

In `Used`, the fact `C = 0` proves the remaining goal. `Applied` uses it to
cover the premise of the certified rule `Rule`, and `Twice` uses two `HAVE`
steps for the two premises of `Rule2`. `Wrong` asserts a fact that `H` does
not give and stays unresolved. `OnlyFact` drops the fact with `BY ONLY`, and
`OutOfScope` uses a fact from a closed subproof. Both stay unresolved.

```tla
---- MODULE Have ----
CONSTANT C, D, E
ASSUME R == E = 3
THEOREM Rule == ASSUME H :: C = 0 PROVE E = 3 BY ONLY R
THEOREM Rule2 == ASSUME H :: C = 0, K :: D = 1 PROVE E = 3 BY ONLY R
THEOREM Used == C = 0 => C = 0
<1> HAVE C = 0
<1> QED OBVIOUS
THEOREM Applied == C = 0 => E = 3
<1> HAVE C = 0
<1> QED BY Rule
THEOREM Twice == C = 0 => (D = 1 => E = 3)
<1> HAVE C = 0
<1> HAVE D = 1
<1> QED BY Rule2
THEOREM Wrong == C = 0 => C = 0
<1> HAVE D = 1
<1> QED OBVIOUS
THEOREM OnlyFact == C = 0 => C = 0
<1> HAVE C = 0
<1> QED BY ONLY R
THEOREM OutOfScope == C = 0 => C = 0
<1>a. C = 0 => C = 0
  <2> HAVE C = 0
  <2> QED OBVIOUS
<1>b. C = 0 OBVIOUS
<1> QED BY ONLY <1>a
====
```

## CASE steps

TLA+2 §7.4.2 defines the step `σ CASE F` as `σ ASSUME F PROVE G`, where `G` is
the current goal, so the goal stays the same. By §7.4.1 the assumption `F` is
usable in the step's proof iff the step is unnamed. After the step its
assertion `ASSUME F PROVE G` is known, and usable iff the step is unnamed.
tlapm at the pinned commit generates that assertion (`Pcase` in
`Proof.Simplify`). For a named assertion step, `prove_assertion` in
`Proof.Gen` adds the assumptions to the step's context as hidden facts, and
the step's own name, cited inside its proof, denotes them. A `CASE` step is
not a split by itself: a later step or QED proves `G` from the branch
assertions, for example `<1> QED BY <1>1, <1>2` when one of the conditions
always holds.
[TLA+ Version 2, §§7.4.1–7.4.2](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=27) ·
[tlapm `Proof.Simplify`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L424-L430) ·
[tlapm `Proof.Gen`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L184)

This is the `CASE` *proof step*. The `CASE` *expression*
(`CASE p1 -> e1 [] …`) belongs to the data semantics, and nothing here
changes it.
[CASE expressions](tla-semantic-coverage.md#row-1-set-algebra-products-and-case)

The profile admits a named `<n>a. CASE P` on the current goal, after label
rewriting. The current goal is the theorem's goal, a subproof's assertion or
the goal left by an earlier step, such as `TAKE`.

- **Scope.** The projection adds `P` as a generated expression definition,
  with the `NEW`, `TAKE` and `PICK` constants in scope. `P` is resolved where
  the step is written. An undeclared name fails with `unknownName`, and `P`
  must lower at constant level. The step's proof proves the current goal.
- **Branch assumption.** In the step's proof, `P` is a further local
  hypothesis, `FactRef.caseCondition`. Following tlapm for a named step, it
  is usable only when the step's own name is cited there: `BY <1>1`,
  `BY ONLY <1>1` or `USE <1>1`. `OBVIOUS` and a `BY` that does not cite the
  name cannot use it, and `USE ONLY` drops it. It ends with the step's proof,
  and `P` is not usable after the step.
- **Branches.** After the step, the step's name cites `FactRef.branch`, which
  stands for `ASSUME P PROVE G` and not for a formula. No leaf certifies a
  formula from a branch, so a branch alone does not prove `G`, and a branch
  cited in another block or for another goal is unresolved.
- **Rule.** A leaf whose usable facts, other than domain formulas and `PICK`
  bodies, are exactly two branches of its own block applies
  `ExactCertificate.caseSplit`. The facts can be cited, as in
  `QED BY ONLY <1>1, <1>2`, or made usable by `USE <1>1, <1>2`. The goal and
  local hypotheses must be those the branches were proved under. Each
  intervening `WITNESS`, `SUFFICES`, `TAKE`, `PICK` or `HAVE` step drops them.
  The rule requires `Complementary` conditions, checked in the expanded terms
  and in the leaf's folded views:
  - `l = r` and `l # r`, or `e \in S` and `e \notin S`, with the same operands
    in the same order, in either order of the steps;
  - a `booleanValued` `P` and `~P`, in either order of the steps.

  For a valuation that satisfies the context, one of the two conditions is the
  true value. Equality and membership always denote Boolean values. A Boolean
  `P` that is not true is false, and then `~P` is true. That condition
  completes the context of its branch certificate, which gives `G`. Neither
  condition is a hypothesis of the obligation or of the enclosing context.
  The axioms are still `propext`, `Classical.choice` and `Quot.sound`.
- **Limits.** An unnamed `CASE` fails with `unsupportedCase`. Its assumption
  is usable in its proof, and its assertion after it, both under tlapm and
  TLA+2. A proof block that holds only a QED step remains outside the profile,
  so a `CASE` step's proof is a leaf or a block with at least one step before
  QED. There is no other coverage rule: three or more cases, disjunctive
  coverage by a fact `P \/ Q`, operands written in another order
  (`C = 0` and `0 # C`), a condition outside `booleanValued` and a QED with a
  further usable fact stay unresolved, and so do branches proved before a
  step that changes the goal or the context. A branch is not usable as the
  formula `P => G`.

In `Split`, each step cites itself to cover the premise of a certified rule,
and QED combines the complementary branches `C = 0` and `C # 0`. `Missing`
omits the second step's proof, `Incomplete` uses `C = 0` and `C = 1`, and
`Unconditional` cites one branch as a proof of the goal. `Uncited` does not
cite the step in its proof. All four stay unresolved.

```tla
---- MODULE Case ----
CONSTANT C, D, E
ASSUME R == E = 3
THEOREM Zero == ASSUME H :: C = 0 PROVE E = 3 BY ONLY R
THEOREM Other == ASSUME H :: C # 0 PROVE E = 3 BY ONLY R
THEOREM Split == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE C # 0 BY <1>2, Other
<1> QED BY ONLY <1>1, <1>2
THEOREM Missing == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE C # 0
<1> QED BY ONLY <1>1, <1>2
THEOREM Incomplete == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE C = 1 BY ONLY R
<1> QED BY ONLY <1>1, <1>2
THEOREM Unconditional == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. E = 3 BY ONLY <1>1
<1> QED BY ONLY <1>2
THEOREM Uncited == E = 3
<1>1. CASE C = 0 BY Zero
<1>2. CASE C # 0 BY <1>2, Other
<1> QED BY ONLY <1>1, <1>2
====
```

## Temporal invariant certificates

`Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant` is a separate,
opt-in profile for one temporal proof shape, the invariance pattern of
TLA+2 §§7.7–8:

```
THEOREM T == Spec => []Inv      \* Spec == /\ Init /\ [][Next]_v /\ …
<1>a. Init => Inv               <leaf>
<1>b. Inv /\ [Next]_v => Inv'   <leaf>
<1>c. QED BY <1>a, <1>b DEF Spec
```

It does not change `prepare` or the constant-level profile above.
[Definitions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/TemporalInvariant/Defs.lean) ·
[Rule](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/TemporalInvariant/Thms.lean) ·
[Inline extraction checks](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/TemporalInvariant/Examples.lean)

- **Executable parsing and extraction.** `extract source name` is a pure
  function on the parsed module. It returns a `Plan`: the theorem and `Spec`
  units, the names `Init`, `Inv` and `Next`, the subscript variables, both
  steps with their assertions and leaves, and the QED leaf. It compares names
  as written. The diagnostics cover wrong initial, invariant, action and
  subscript names, an unprimed consequent, a missing or extra step, QED
  without both step citations or without `DEF Spec`, a `Spec` that is not a
  junction list, and other statement shapes. `Plan.unresolved` lists `OMITTED`,
  missing and nested leaves. `Plan.project` appends both assertions as
  anonymous theorems after the original units, ready for resolution, and
  `DataElab.Temporal.lowerStatement` or `lowerActionStatement` lowers them.
  Quoting the lowered terms into Lean is the caller's executable step.
- **Kernel-checked transport.** A `Decomposition statement initialStep preserveStep`
  states, as equalities between lowered terms, that the steps use the
  statement's initial predicate, invariant, action and observation.
  `Decomposition.sound` derives the lowered statement in every behavior from
  three `Obligations`, using `Formula.spec_invariant`:
  - `initial`: `init → inv`.
  - `preserve`: `inv ∧ [next]_v → primed`.
  - `prime`: `primed → inv` at the successor.
  A `Certificate` adds the source leaves and requires all of them to be
  admitted, so a tree with `OMITTED` has a decomposition but no certificate.
- **Reading of the leaves.** The obligations are propositional readings of
  each assertion's lowered components under the Boolean `holds` of the
  interpretation. A leaf is admitted by its kind (`OBVIOUS` or `BY`). The
  certificate needs Lean evidence for each admitted leaf. It does not check
  the leaf as TLA+ reasoning.

Outside this profile:
- other temporal rules (WF/SF, leads-to, `INSTANCE`d temporal theorems);
- nested proofs and `ASSUME … PROVE` steps;
- a `Spec` written with infix `/\`;
- general TLAPS backends.

The pinned BoundedQueue tree and its controls are described in
[QueueSafety proof tree](tla-sequences.md#queuesafety-proof-tree).

## Temporal invariant citations

`Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations` is an opt-in
bridge on top of the temporal invariant profile. One admitted leaf of the tree
cites a theorem imported through named nullary `INSTANCE` namespaces with
constant replacements (TLA+2 §7.7). For example:

```
---- MODULE ImportLib ----                ---- MODULE Host ----
CONSTANT c, k                             CONSTANTS d, j
ASSUME NonZero == c # 0                   VARIABLE x
THEOREM Imp == k = 1 => c # 0             ASSUME Fact == d # 0
<1> HAVE k = 1                            I == INSTANCE ImportLib WITH c <- d, k <- j
<1> QED BY ONLY NonZero                   Init == x = j
                                          Inv == x = 1 => d # 0
                                          Next == x' = x
                                          Spec == /\ Init /\ [][Next]_x
                                          THEOREM Safety == Spec => []Inv
                                          <1>1. Init => Inv
                                            BY ONLY I!Imp, Fact DEF Init, Inv
                                          <1>2. Inv /\ [Next]_x => Inv'
                                            BY DEF Inv, Next
                                          <1>3. QED BY <1>1, <1>2 DEF Spec
```

Here `I!Imp` is `ASSUME d # 0 PROVE j = 1 => d # 0`. `Inv` is not that goal:
`<1>1` follows from the goal together with `Init`, at every rigid environment,
and the premise is the cited host fact. Given `Fact`, `Inv` holds outright,
and TLAPS proves `<1>1` by `BY ONLY Fact`. So the fixture shows how a source
leaf is discharged through the replayed import, not that the theorem needs
the import.
[Definitions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/TemporalCitations/Defs.lean) ·
[Rule](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/TemporalCitations/Thms.lean) ·
[Fixture and controls](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/TemporalCitations/Examples.lean)

- **Executable reading. These steps prove nothing.**
  - `readLeaf` reads the step's own source proof and records it as a `Source`:
    label, position, `ONLY`, the path and theorem, the unit of the head
    `INSTANCE`, the cited facts and the leaf as `extract` records it.
  - The leaf must be `BY`. Its facts must be exactly one `P!…!Q!T`, with `P` a
    named nullary `INSTANCE` before the theorem, together with named host
    `ASSUME`s before it. Nothing else is accepted: no definitions, steps,
    hypotheses, a second citation, or a citation in QED or in a nested proof.
  - `companion` is `Plan.project`, with every unit at its original index.
    Named `ASSUME N == F` and `THEOREM N == F` read as `N == F`, other
    theorems lose their proofs, and `USE` or `HIDE` becomes an anonymous
    `TRUE`.
  - `certifyLeaf` replays the citation in that module with
    `InstanceTheorems.importTheorem`. That covers the origin, private
    namespaces and constant replacements. Each WITH replacement must also be
    declared before the cited `INSTANCE`.
  - Each cited fact is lowered in the same `checkCompanion` environment. Its
    folded view must keep no definition outside the leaf's `DEF`. Named
    `ASSUME`s and theorems count as definitions here.
  - Every imported premise must equal a cited fact as an expanded term
    (`renames some`). A module assumption the leaf does not cite discharges
    nothing, with or without `ONLY`, and so does a `USE`d one.
- **Kernel-checked transport.**
  - A `Citation`'s constructor is private. It records `Source.cited` (the
    recorded leaf cites the theorem and every fact) and that the imported
    obligation has the cited name.
  - `Citation.goal_holds`: at every valuation where the cited facts hold, the
    imported goal holds. It reuses `InstanceTheorems.Import.valid`.
  - `Citation.sound_initial` and `sound_preserve` instantiate
    `TemporalInvariant.Certificate.sound`. The facts must hold at the given
    rigid environment, in every state. The evidence for the cited leaf must
    hold at every rigid environment where the imported goal holds. The facts
    constrain only the given environment, so they cannot replace the goal.
  - `Citation.Binds` requires the source leaf to be one of the certificate's
    recorded leaves, at that position. The proof does not use it. It records
    provenance only: `Certificate.leaves` is a field the caller fills, so the
    kernel does not tie the certificate to the parsed `Plan`. In the fixture
    that tie comes from quotation.
- **Boundary between parser, quotation and kernel.**
  - Parsing, extraction, import replay, lowering and quotation run at
    elaboration time, in compiled code.
  - The kernel never sees an `Import` value: its library obligation holds
    closures. So the fixture's `certifiedSafety` is stated for every
    `Citation` whose `view` is the quoted one. In the same file, `by_elab`
    obtains that view from `certifyLeaf` on the fixture source.
  - The kernel checks the `TemporalInvariant.Certificate` equalities on the
    terms lowered from `checkCompanion` by `rfl`. It also checks the binding to
    the quoted leaves and the two leaves' evidence. The Lean evidence for `<1>1` takes the goal
    `j = 1 => d # 0` and `Init`, and gives `Inv`.
  - A concrete model has an environment where `Init` holds, and both `Inv` and
    the goal fail. So evidence in that shape needs the goal. In the same model,
    the goal, `Fact` and `Init` hold and the leaf of a changed
    `Inv == x = 1 => d # 1` fails.
  - A walk over the file checks that the proof of `certifiedSafety` goes
    through `Citation.sound_initial` and does not call `Certificate.sound`
    directly. The statement alone would also follow from `Fact` by that rule. The
    transitive axiom audit allows only `propext`, `Classical.choice` and
    `Quot.sound`.

**Controls** (`#guard`s on `certifyLeaf`):
- **Premise:** a missing premise, an uncited one with or without `ONLY`, one
  that is only `USE`d, and a wrong cited fact. A folded fact without `DEF` is
  rejected, and accepted with it. A fact that is a named `ASSUME` or theorem
  is folded in the same way.
- **Replacement:** swapped replacements, another constant, and a constant
  declared after the `INSTANCE`, explicit or implicit (resolution rejects
  both). A state variable is not accepted as a replacement.
- **Origin:** an instantiated assumption, a namespace that is not an
  `INSTANCE` or comes after the theorem, an `INSTANCE` of another module with
  a theorem of the same name, and a `LOCAL` nested namespace. The exported
  nested `H!K!Imp` is accepted.
- **Leaf:** the uncited `<1>2`, an unknown step, two citations, the citation
  moved to QED, `OMITTED` and nested leaves, and a definition cited as a fact.
- **Goal:** a changed step goal fails extraction. A changed `Inv` passes the
  reading and fails in the kernel, as above.

**Pinned SANY and TLAPS.** `tests/semantics/tla-instance-theorems/check.py
--sany --tlapm` stages eight of these hosts.
- SANY `bc1b506b` accepts them as written.
- tlapm `1.6.0-pre` ([accepted archives](tla-instance-theorems.md#pinned-tools)) reads them with
  `EXTENDS TLAPS` and `PTL` in QED, which this profile does not parse. It
  proves the cited `<1>1` with and without `ONLY`, `<1>2` and QED. It fails
  `<1>1` with the premise uncited or a wrong fact cited, and with the changed
  `Inv`.
- TLAPS also proves `<1>1` by `BY ONLY Fact` and with swapped replacements, from
  `Fact` alone. The bridge rejects both because they do not use the import.

**Limits.**
- Only module assumptions cited in the same leaf discharge premises. Local
  hypotheses, earlier steps or theorems, inferred premises and `USE`d facts do
  not.
- One citation per leaf, constant replacements only, and the temporal
  invariant tree only.
- Whether the leaf follows from the imported goal is not checked
  syntactically. It needs Lean evidence from that goal, valid at every rigid
  environment.
- Integrating the replay into `prepare` remains open. For a fragment of
  library proofs, the import is kernel-visible as a first-order certificate:
  see [Kernel-checked citation certificates](#kernel-checked-citation-certificates).

## Kernel-checked citation certificates

`Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates` restates a
replayed citation as plain first-order data, which the kernel rechecks by
evaluation. A fixture theorem can then use the certificate itself. Before,
`TemporalCitations` stated its fixture theorem for every private `Citation`
with a quoted view.
[Definitions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/CitationCertificates/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/CitationCertificates/Thms.lean) ·
[Fixture and controls](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/CitationCertificates/Examples.lean)

- **Data.**
  - `Derivation` proves a goal from a list of expanded formulas. Its rules are
    `premise i`, `HAVE F` on `H => G` (with `H` an equality, a membership or a
    Boolean literal), and the `SUFFICES F` cut. Formulas are compared with
    `renames some`, which limits them to its fragment.
  - `ImportCertificate` holds an `Origin` (library module, theorem name and
    unit, the units of its assumptions, host module, INSTANCE path, and the
    host unit of the head INSTANCE). It also holds the library premises and
    goal, their `Derivation`, the substitution, and the substituted host
    premises and goal.
  - `LeafCertificate` holds an import certificate, the cited host facts as
    formulas, and the leaf's `Source`.
- **Checks (`Bool`, evaluated by the kernel).**
  - `ImportCertificate.check`:
    - the derivation proves the library goal from the library premises;
    - there is one premise per recorded assumption unit;
    - the host premises and goal are the library ones under the substitution
      (`renames`);
    - every substitution pair maps a distinct declaration of the library
      module to a host declaration before the head INSTANCE.
  - `LeafCertificate.check` adds three conditions:
    - every substituted premise is a cited fact;
    - the recorded leaf is a `BY` leaf with the source's `ONLY` flag, citing
      `citationText path name` and every named fact;
    - the leaf's theorem, path and INSTANCE unit are the origin's.
- **Kernel theorems (`Thms`).**
  - `Derivation.sound` and `ImportCertificate.valid`: a passing check gives
    the substituted judgment in every interpretation. The library goal comes
    from the derivation, not from the certificate's word, and
    `InstanceTheorems.eval_of_renames` transports it along the substitution.
  - `LeafCertificate.goal_holds` gives the substituted goal wherever the cited
    facts hold.
  - `sound_initial` and `sound_preserve` plug it into
    `TemporalInvariant.Certificate.sound`. As for `Citation`, the leaf evidence
    must hold at every rigid environment where the goal holds.
    `LeafCertificate.Binds` ties the certificate to a recorded leaf and its
    position.
- **Compiled construction.**
  - `LeafCertificate.certify` runs `TemporalCitations.certifyLeaf`.
  - `derivationOf` then translates the library's `ExactCertificate`. Fact
    reuse becomes `premise`, `HAVE` and `SUFFICES F` map to the matching
    rules, and steps and weakening pass through. Any other rule is
    `untranslated`.
  - It rejects any certificate that fails `check`.
- **Fixture** (the unchanged source fixture above).
  - `by_elab` quotes the certificate that `certify` builds, together with the
    temporal terms lowered in the replay environment.
  - `quoted_eq` shows by `rfl` that the quoted certificate is the literal
    written in the file: library premise `c # 0`, goal `k = 1 => c # 0`,
    derivation `have (k = 1) (premise 1) (premise 0)`, substitution
    `c ↦ d, k ↦ j`, host premise `d # 0`, goal `j = 1 => d # 0`, and the cited
    fact `d # 0`.
  - `expected_check` evaluates `check` on it (`decide +kernel`).
  - `certifiedSafety` applies `LeafCertificate.sound_initial` with that check.
    It takes only the host assumption `d # 0` as a hypothesis, not a
    `Citation`.
  - A walk over the file confirms that the proof reaches neither `Citation`
    nor `Certificate.sound` directly. The transitive axiom audit allows only
    `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel controls** (`decide +kernel` on mutated certificates; each `check`
  is `false`):
  - **Identity:** another library module or theorem name, another INSTANCE
    path, and an INSTANCE unit before the replacements.
  - **Replacement:** swapped, both to `j`, and a library constant left in the
    host. With the host statement swapped as well, the import checks, but its
    premise `j # 0` is no cited fact.
  - **Premise:** a library premise omitted (the derivation needs it), a host
    premise omitted, no cited fact, the wrong fact `Other`, and a fact that
    the source leaf does not cite.
  - **Goal as authority:** the goal as its own library premise with derivation
    `premise 0`. The import checks, but its premise `j = 1 => d # 0` is no
    cited fact.
  - **Conclusion:** a changed host goal, a changed library and host goal, and
    a derivation without the `HAVE`.
  - **Leaf:** the certificate does not bind the preservation step.
- **Compiled controls** (`#guard`): an uncited premise and swapped
  replacements propagate from the reading. The nested `H!K!Imp` path is
  accepted with the composed substitution. A library proof whose QED reuses an
  earlier theorem is `untranslated`.
- **Boundary.**
  - Parsing, resolution, INSTANCE replay, lowering, the library's exact check
    and `derivationOf` are compiled. The kernel checks their output, the
    certificate, and nothing upstream of it. It does not verify source text.
  - The fixture's `import all` of `Resolution.Names` lets the kernel unfold
    the derived `DecidableEq` on binding identities.
  - Whether the leaf follows from the substituted goal is still Lean evidence.
    A changed `Inv` is caught there, as in `TemporalCitations`.
- **Limits.**
  - The derivation fragment covers fact reuse, `HAVE`, `SUFFICES F`, steps and
    weakening, over the `renames` fragment. Earlier theorems, rule
    applications, `WITNESS`, `SUFFICES ASSUME NEW`, `PICK` and `CASE` are not
    translated.
  - It covers one leaf, one citation, constant replacements and cited module
    assumptions, as in `TemporalCitations`.

## Verification

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Examples
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Examples
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Examples
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Examples
python3 -I tests/semantics/tla-sequence-source/check.py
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
with `DEF`, and the out-of-scope `DEF` rejections are in the same
module, which also fixes the axiom closure of both `checkExact_sound`
theorems with `#guard_msgs`.
The usable-context regressions certify `OBVIOUS`, `BY DEF Id` and
`BY ONLY H` leaves from `USE`. The matching `HIDE` of a fact or a
definition, `BY ONLY` and `USE ONLY` leave them unresolved. A cited hidden
fact certifies again. They check that a child's `USE` or `HIDE` reaches
neither its siblings nor QED, nor the next theorem. They also check that a
parent's `USE` reaches two levels down. Module-level `USE` and `HIDE` take
effect from their position, and a usable certified rule is applied unless
`ONLY` drops it. Forward, private and current steps, the theorem being
proved, later or `LET`-local definitions and hypotheses outside their proof
are rejected at the directive.
The label regression module has 21 theorems. It certifies selections in goals,
hypotheses, steps and a rule's premise and conclusion. It covers `DEF` of the
owner and of an inner definition, `USE … DEF` and `HIDE DEF` inside the
selected expression, an outer label with a nested one, an operator argument,
parameter order, a shadowing caller binder and the capture pair. Wrong
actuals, reversed order, hidden inner definitions and the captured reading
stay unresolved. Other regressions show that labels are transparent in an
unfolded definition, that labels under different containing labels can share
a name, and that a labelled domain and a `LOCAL` definition's label can be
selected. They reject missing, extra, formal, repeated and outer-scope label
parameters, duplicate labels, wrong arities, actuals that are bound only at
the label, forward, self, nested, hypothesis and constant selections, labels
in statements, `LET`, `LAMBDA`, `EXCEPT`, prime, `ENABLED` and infix
definitions, chained and positional selectors, and selections in `BY` and
`DEF`.
The witness regression module has 17 theorems. It certifies a domain formula
from a hypothesis or a module assumption, a hidden goal domain made usable,
a hidden witness definition made usable, a step in a subproof, a body with
its own binder, a binder whose domain mentions `x`, and an instance through
`DEF P` that does not capture. Missing usable domain facts, an invalid
witness, a wrong instance, another domain, a hidden goal domain, use of the
domain formula after the step, the captured reading, a hidden witness
definition and an extra usable fact stay unresolved. Other regressions
reject a bound, `LET`-local, later or `VARIABLE` witness and the unsupported
shapes listed above.
The `SUFFICES` regression module has 17 theorems. It certifies the step with
`NEW` and `NEW CONSTANT`, a vacuous body proved from a hypothesis, a
`WITNESS x \in D` after the step, two nested steps, a step in a subproof, a
step after a certified assertion that is cited after it, a hidden goal domain
made usable in the step's proof, and a QED under `BY ONLY` that uses the
domain formula. A missing step proof, a missing QED proof, another domain, a
wrong reduced goal, a domain that does not prove the reduced goal, a hidden
goal domain, use of the assertion after the step and an extra usable fact
stay unresolved. Other regressions certify subproofs that use the assertion
and the domain formula, and the same `NEW` name in two theorems. They reject
`x` in the step's proof, after the block, in a later theorem and in its own
domain. They also reject a `NEW` name that is already declared or bound again, a
`VARIABLE` domain and the unsupported shapes. `#guard`s check that `freshIn`
fails on a mention of the constant and on `CASE`.
The formula `SUFFICES` regression module has 23 theorems, including the two
rules it cites. It certifies a cut through a certified rule, a step proof that
uses `F` directly, two chained steps, `F` used in a subproof of the step's
proof, a step in a subproof, a step after a certified assertion that QED cites,
`F` written with a definition made usable by `DEF`, a QED under `BY ONLY`
that drops a fact made usable by `USE`, an `F` that mentions a `TAKE`
constant and is proved from its domain formula, and a step after
`SUFFICES ASSUME NEW`. A missing step proof, a missing QED proof, a step proof
that does not give the goal, a QED that does not give `F`, `F` under `BY ONLY`
and after `USE ONLY`, `F` in the rest of the block, in a later step and in the
enclosing block, `F` hidden behind a definition and an extra usable fact stay
unresolved. `#guard`s check that `F` is usable in the step's proof after its
citations and not in QED, that `ONLY` and `USE ONLY` drop it and that a
missing step proof stays missing. Other regressions reject a named step, an
undeclared name, a `VARIABLE` formula and a citation of the unnamed step.
The `SUFFICES ASSUME H PROVE F` regression module has 25 theorems, including
the two rules it cites. It certifies a step proof that discharges `H` from a
module assumption, a step proof that applies the sequent in a subproof to a
goal it changes, two chained steps, a step in a subproof, `H` used in a later
step's proof that QED cites under `BY ONLY`, `H` written with a definition made usable
by `DEF`, an `H` that mentions a `TAKE` constant and is given by its domain
formula, and a step after `SUFFICES ASSUME NEW`. A missing step proof, a
missing QED proof, a fact that does not give `H`, a QED that does not give
`F`, a premise or conclusion that does not match, the sequent used as an
unconditional `F`, `H` used in the step's proof, the sequent under `BY ONLY`
and after `USE ONLY`, `H` under `BY ONLY` and after `USE ONLY`, the sequent
after the step, `H` in the enclosing block and `H` hidden behind a definition
stay unresolved. `#guard`s check that the sequent is usable in the step's
proof and `H` in QED, each after the citations, that `ONLY` drops both and
that a missing step proof stays missing. Other regressions reject a named
step, two assumptions, a labelled assumption, an undeclared name in `H` and
in `F`, a `VARIABLE` assumption and a citation of the unnamed step.
The `TAKE` regression module has 20 theorems. It certifies the step, a
renamed constant cited by a later step, a goal whose body binds the
constant's name, a vacuous body proved from a hypothesis, a `WITNESS` after
the step, two nested steps, a step after `SUFFICES`, a step in a subproof, a
certified step cited after the step, a goal domain made usable by
`USE DEF`, and a QED under `BY ONLY` that uses the domain formula. A missing
QED proof, another domain, a smaller domain, a larger domain, a hidden goal
domain, a wrong reduced goal, the captured reading, a goal without a usable
fact and an extra usable fact stay unresolved. Other regressions certify a
subproof that uses the domain formula, a nested `TAKE` in a step proof, and
the same name in two theorems. They reject `x` before the step, after the
block, in a later theorem and in its own domain, a declared name, a second
`TAKE x`, a `TAKE x` after `NEW x`, `x` bound again by a later step, a
`VARIABLE` domain and the unsupported shapes above.
The `PICK` regression module has 19 theorems. It certifies a vacuous body, a
step's proof that uses `WITNESS`, a later step that cites the instance, a QED
under `BY ONLY` that uses the domain formula, two nested steps, a step after
`TAKE`, a step in a subproof and an empty domain justified by a hypothesis.
A missing proof of the existential, no usable evidence, wrong evidence,
another domain, an unjustified empty domain, a missing QED proof, a goal the
instance does not give, the instance under `BY ONLY`, the existential after
the step, a non-Boolean body and an extra usable fact stay unresolved. Other
regressions certify subproofs that use the domain formula and the instance,
a `PICK` in a step's proof, and the same name in two theorems. They reject
`x` in the step's proof, before the step, after the block, in a later theorem
and in its own domain, a declared name, a second `PICK x`, `PICK x` after
`NEW x` or `TAKE x`, `x` bound again in `P` or by a later step, `WITNESS x`
on a goal bound by `x`, `VARIABLE` domains and bodies, and the unsupported
shapes. `#guard`s check `booleanValued` on a formula, a declaration and a
connective over a witness.
The `HAVE` regression module has 21 theorems, including the two rules it
cites. It certifies a fact used by QED, by a later step cited under
`BY ONLY`, and for the premise of a cited rule, two `HAVE` steps for a rule's
two premises, a fact equal to the antecedent through `USE DEF`, binders in
both the antecedent and the remaining goal, which the copy of `G` numbers
differently, a fact used in a subproof of a later step, a `HAVE` in a
subproof, and a `HAVE` after `TAKE`. A fact that the antecedent does not give,
a fact that only a usable `USE` fact gives, a missing QED proof, the fact
under `BY ONLY` and after `USE ONLY`, a fact from a closed subproof, the
antecedent after the step, one conjunct of the antecedent, a non-Boolean
antecedent and an extra usable fact stay unresolved. A `#guard` checks that
the implicit proof can use only the antecedent and that QED can use only the
fact. Other regressions reject a named `HAVE`, a goal that is not written
`H => G`, a second `HAVE` on a goal that is no longer an implication, a goal
named by a definition, an attached proof, an undeclared name, a `VARIABLE`
fact, and citations of a `HAVE` step, of the current step from its own proof
and of a later step.
The `CASE` regression module has 25 theorems, including the three rules it
cites. It certifies an equality pair, a negation pair, a negation pair in
reverse order, a membership pair, branches made usable by `USE` in the
step's proof and before QED, a condition equal to its pair's through
`USE DEF`, a split in a subproof and a split after `TAKE`. A missing branch
proof, incomplete coverage, one branch, a branch cited as a proof of the goal,
a step proof that does not cite the step, a condition dropped by `USE ONLY`,
a sibling's condition, the condition after the step, a condition hidden
behind a definition, a non-Boolean condition, swapped operands, three cases,
an extra usable fact and branches before a `HAVE` stay unresolved. `#guard`s
check that the step's name cites the condition in its proof and the branch
after it, that the condition is not usable without that citation or after
`USE ONLY`, and that a missing branch proof stays missing. Other regressions
reject an unnamed step, an undeclared name, a `VARIABLE` condition, a
repeated step name, a forward citation and a citation of a step of a closed
block.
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
statement names.
For the four usable-context regression modules, SANY v1.7.4 accepts the
source. TLAPS `1.6.0-pre` at
[`f0757214c0dc34f8a5ad952481c294853738c09d`](https://github.com/tlaplus/tlapm/tree/f0757214c0dc34f8a5ad952481c294853738c09d)
(x86-64 Linux archive SHA-256
`48bf961665547bb6789b73a494a5b1d692003c59cce3a8a8ee0e5171c59e1314`)
proves every leaf this profile certifies. It fails on every leaf the profile
leaves unresolved except `Extra`, whose two usable facts TLAPS combines.
That includes each `HIDE`, `BY ONLY` and `USE ONLY` negative, the QED after a
nested `USE` and the sibling of that block. In TLAPS, `BY ONLY` hides facts
but not definitions, `USE ONLY` hides earlier usable facts, and a directive's
effect ends with its block. See `By`, `Use` and `Hide` in `Proof.Simplify`
and `Proof.Gen` at that commit. SANY rejects a forward, private, missing or
later name in a directive, `HIDE T!H`, and an empty `USE`. SANY and TLAPS
accept `USE` of the current step, of the theorem being proved, of `T!H`
outside its proof, of a formula and in a named step, and SANY accepts
`USE MODULE M`. TLAPS reports a parse error for `USE MODULE M`. The profile
rejects all of those forms.
For the label regression module
(SHA-256 `d6579859f076f616f052d3d90f2ad086ebe5dcfaa7169569ff68982f112f97a5`,
the text of `labelSelection` in the regressions with a final newline), SANY
v1.7.4 accepts the source. The same TLAPS proves every leaf of the 14
theorems this profile certifies, including `Selected` without `DEF F`. It
fails on the 7 leaves the profile leaves unresolved: `WrongActual`, `Inner`, `Reversed`, `ShadowedWrong`,
`Captured`, `ArgumentHidden` and the QED of `UsableHidden`. In tlapm, label
selections are always expanded while the definitions inside them keep their
usability. SANY accepts the transparency module with the shared inner name,
the labelled domain and the `LOCAL` definition, and TLAPS proves its four
theorems, which the profile certifies. SANY rejects missing, extra, formal,
repeated and outer-scope label parameters, duplicate sibling labels, wrong
label and operator arities, forward and self selections, a nested label named
without its containing label, a label in a `LET` definition, labels in
`EXCEPT`, a selection from a constant and `DEF F!lab`. It accepts labels under
prime, `ENABLED`, `LAMBDA` and in a `LET` body, labels in theorem statements
and infix definitions, `T!H` as an expression, chained and positional selectors
and selections in `BY`. The profile rejects all of those forms.
For the witness regression module (SHA-256
`6e9a7cc496cddbe10e2e6b0904f97e5ef8bfe08dd8971a4a786095bd466dbc4c`, the
text of `witnessSteps` in the regressions with a final newline), SANY v1.7.4
accepts the source. The same TLAPS proves the 8 theorems this profile
certifies. It fails on 7 of the 9 the profile leaves unresolved: `Invalid`,
`WrongInstance`, `OtherDomain`, `HiddenDomain`, `DomainFact`, `Captured` and
`HiddenWitness`. For `OtherDomain` and `HiddenDomain` it fails on the
generated `E \subseteq D` and `D \subseteq Dom`. In `Invalid`, it proves
`2 \in D` inside the generated `SUFFICES` proof, where the goal `C = 2` and
`C = 1` are contradictory, and fails on QED. It proves `NoDomain`, because
tlapm uses the theorem's hypotheses by default, and `ExtraFact`, which
combines two usable facts. See `Witness` in `Proof.Simplify` at the pinned
commit. The rejection regressions use `CONSTANT C, D` and `VARIABLE v`. SANY
rejects the bound, `LET`-local and later witnesses. It accepts the others.
TLAPS proves the `VARIABLE`, unbounded, two-name, second `WITNESS` and named
step forms. It fails on `WITNESS 1`, `\notin`, a universal goal and a goal
named by a hidden definition. The profile rejects all of those forms.
For the `SUFFICES` regression module (SHA-256
`9787b0fce3185807519accf082fb3194a428ecaceb8e5556d465614ead1b63d2`, the
text of `sufficesSteps` in the regressions after its first line break), SANY
v1.7.4 accepts the source. The same TLAPS proves the 9 theorems this profile
certifies. It fails on 5 of the 8 the profile leaves unresolved: on the step's
proof of `OtherDomain` and `HiddenDomain`, and on QED of `WrongReduced`,
`DomainGuard` and `NotAfter`. It reports a missing proof for `Missing` and
`MissingQed`. It proves `ExtraFact`, which combines two usable facts. It
also proves the subproof and repeated-name modules, which the profile
certifies. In the rejection regressions, SANY rejects `x` in the step's
proof, after the block, in a later theorem and in its own domain, the
declared `C` and the `x` bound again in `P`. For a second `NEW x` it only
warns, and TLAPS proves that module. SANY accepts the named, formula,
unbounded, two-name, extra-hypothesis, `NEW VARIABLE` and `VARIABLE`-domain
forms. TLAPS proves the named, formula, unbounded, extra-hypothesis and
`VARIABLE`-domain forms. It fails on the two-name and `NEW VARIABLE` forms,
whose goals do not hold. The profile rejects all of those forms.
For the formula `SUFFICES` regression module (SHA-256
`ae048bf5904de5a0f9584fc4a51cc4aab5eeb8521de8db7a5f9a2ed5ae270bbc`, the
text of `sufficesFormulaSteps` in the regressions after its first line
break), SANY v1.7.4 accepts the source. The same TLAPS proves the 12 theorems
this profile certifies and the two rules. It fails on 8 of the 11 the profile
leaves unresolved: on the step's proof of `WrongJustification`, `Only` and
`HiddenDefinition`, on the inner QED of `UseOnly`, on QED of `WrongRest`,
`NotAfter` and `NotEnclosing`, and on `<1>a` of `NotInStep`. Its `--summary`
reports a missing proof for `Missing` and `MissingQed`. It proves
`ExtraFact`, which combines two usable facts. So in TLAPS, as here, `F` is
usable in the step's proof but not under `ONLY`, and not in the rest of the
block or the enclosing one. The rejection regressions use `CONSTANT C, D`,
`VARIABLE v` and the goal `C = 0`. SANY reports the undeclared `x` and the
cited `<1>1` as unknown operators. It accepts the named,
`ASSUME D = 0 PROVE C = 0` and `VARIABLE` forms. TLAPS proves the named
step's proof, where `F` is usable, and fails on its QED. It fails on both
leaves of the `ASSUME … PROVE` and `VARIABLE` forms, whose goals do not
follow. The profile rejects all of those forms.
For the `SUFFICES ASSUME H PROVE F` regression module (SHA-256
`19afc56e567ff43aeae3737c384004af3f42bebe15d720ff1b7ead6717f2133f`, the
text of `sufficesSequentSteps` in the regressions after its first line
break), SANY v1.7.4 accepts the source. The same TLAPS proves the 8 theorems
this profile certifies and the two rules. It fails on 13 of the 15 the profile
leaves unresolved: on the step's proof of `WrongJustification`,
`WrongPremise`, `WrongConclusion`, `Unconditional`, `PremiseInProof` and
`Only`, on the inner QED of `UseOnly`, and on QED of `WrongRest`, `OnlyRest`,
`UseOnlyRest`, `NotAfter`, `NotEnclosing` and `HiddenDefinition`. Its
`--summary` reports a missing proof for `Missing` and `MissingQed`. So in
TLAPS, as here, the sequent is usable in the step's proof but not as an
unconditional `F`, not under `ONLY` and not after the step, and `H` is usable
in the rest of the block but not in the step's proof, under `ONLY` or in the
enclosing block. The rejection regressions use `CONSTANT C, D`, `VARIABLE v`
and the goal `C = 0`. SANY reports the label `H ::` as not in a definition or
proof step, and the undeclared `x` in `H` and in `F` and the cited `<1>1` as
unknown operators. It accepts the named, two-assumption and `VARIABLE` forms.
TLAPS fails on both leaves of the named and `VARIABLE` forms, whose goals do
not follow. For the two-assumption form it proves QED from the contradictory
`D = 0` and `D = 1` and fails on the step's proof. The profile rejects all of
those forms. A probe module with the step `SUFFICES ASSUME C = 0 PROVE C = 0`
confirms the visibility rule: TLAPS proves `QED OBVIOUS` after the unnamed
step and `QED BY <1>a` after the named step `<1>a`, and fails on
`QED OBVIOUS` after the named step.
For the `TAKE` regression module (SHA-256
`0b4aeedfee863b30d3840da4cbf16d9f34952b300145e2f2d7020056d6ff968d`, the
text of `takeSteps` in the regressions after its first line break), SANY
v1.7.4 accepts the source. The same TLAPS proves the 11 theorems this profile
certifies. It fails on 6 of the 9 the profile leaves unresolved: on the
generated `D \subseteq E`, `D \subseteq {1}` and `Dom \subseteq D` of
`OtherDomain`, `Smaller` and `HiddenDomain`, and on QED of `WrongReduced`,
`Captured` and `NoFact`. It reports a missing proof for `MissingQed`. It
proves `Larger`, whose generated `{1} \subseteq {1, 2}` holds, and
`ExtraFact`, which combines two usable facts. It also proves the subproof
and repeated-name modules, which the profile certifies. In the rejection
regressions, SANY reports `x` before the step, after the block, in a later
theorem and in its own domain as an unknown operator. It reports the declared
`C`, a second `TAKE x`, `TAKE x` after `NEW x` and `x` bound again by a later
step as multiply defined. SANY accepts the named, unbounded, two-name,
two-group, one-of-two, existential, defined-goal, renamed-nested,
`VARIABLE`-domain and inner-binder forms. TLAPS proves the named, unbounded,
renamed-nested and inner-binder forms. It fails on the `TAKE` step itself for
an unbounded `TAKE` of a bounded goal, the reverse, the existential goal and
the goal `All`, whose definition is not usable. It fails on the generated
`D \subseteq v`, and on the two-name, two-group and one-of-two goals, which
do not hold. The profile rejects all of those forms.
For the `PICK` regression module (SHA-256
`7bae94e0337b358f59e0c0afd4f4897ec0f4e898f0a63cda6127152873c98536`, the
text of `pickSteps` in the regressions after its first line break), SANY
v1.7.4 accepts the source. The same TLAPS proves the 8 theorems this profile
certifies. It fails on 6 of the 11 the profile leaves unresolved: on the
step's proof of `NoEvidence`, `WrongEvidence`, `OtherDomain` and
`EmptyDomain`, and on QED of `WrongBody` and `OnlyBody`. It reports a missing
proof for `Missing` and `MissingQed`. It proves `Existential` from the
picked constant, `NonBoolean`, where its Boolean reading of `C` applies, and
`ExtraFact`, which combines two usable facts. It also proves the subproof and
repeated-name modules, which the profile certifies. In the rejection
regressions, SANY reports `x` in the step's proof, before the step, after the
block, in a later theorem and in its own domain as an unknown operator. It
reports the declared `C`, a second `PICK x`, `PICK x` after `NEW x` or
`TAKE x`, and `x` bound again in `P` or by a later step as multiply defined.
SANY accepts the named, unbounded, two-name, two-group, tuple,
`VARIABLE`-domain, `VARIABLE`-body and `WITNESS x` forms. TLAPS proves the
named, unbounded, two-name, two-group and `WITNESS x` forms. It fails on the
step's proof of the `VARIABLE`-domain and `VARIABLE`-body forms, which do
not follow from `H`, and stops with an internal error on the tuple form. The
profile rejects all of those forms.
For the `HAVE` regression module (SHA-256
`afc53cf5ff810c7e8180a44342e39fb96724e1a3ff744d22ec9a7bb87b17b361`, the
text of `haveSteps` in the regressions after its first line break), SANY
v1.7.4 accepts the source. The same TLAPS proves the 11 theorems this profile
certifies, including the two rules. It fails on 6 of the 10 the profile leaves
unresolved: on QED of `Wrong`, `OnlyFact`, `UseOnly` and `Antecedent`, on
`<1>b` of `OutOfScope`, and on the `HAVE` step of `FromUse`. There its
generated `BY ONLY` proof cannot use `A`. `Wrong` passes the `HAVE` step,
because the generated `(D = 1 => C = 0) => (C = 0 => C = 0)` holds, and fails
on QED. It reports a missing proof for `MissingQed`. It proves `Conjunct`,
`NonBoolean`, where its Boolean reading of `C` applies, and `ExtraFact`, which
combines two usable facts. The rejection regressions use `CONSTANT C, D` and
`VARIABLE v`. SANY reports the undeclared `x`, the cited `<1>a` of an unnamed
`HAVE` and the later `<1>b` as unknown operators. It reports a proof attached
to `HAVE` as a proof of a step that does not take one. It accepts the named,
non-implication, second-`HAVE`, universal, defined-goal, `VARIABLE` and
self-citation forms. TLAPS fails on the `HAVE` step for the non-implication,
second-`HAVE`, universal and defined goals. For the named step it fails on QED,
because a named step's fact is not usable. It fails on QED of the `VARIABLE`
form, which does not give `C = 0`. It proves the self-citation, where `<1>a`
denotes the assumptions of the step inside its proof. The profile rejects all
of those forms.
For the `CASE` regression module (SHA-256
`fdd5bb3195703c2186217e36034742acd75ea2ba75653752aa9d73209bf7837c`, the
text of `caseSteps` in the regressions after its first line break), SANY
v1.7.4 accepts the source. The same TLAPS proves the 11 theorems this profile
certifies and the three rules. It fails on 9 of the 14 the profile leaves
unresolved: on QED of `Incomplete`, `OneBranch`, `After`, `Hidden` and
`Changed`, on `<1>2` of `Unconditional`, on the step's proof of `Uncited`
and `UseOnly`, where the condition of the named step is hidden, and on the
second step of `Sibling`. It reports a missing proof for `Missing`. It proves
`NonBoolean`, where its Boolean reading of `C` applies, `Swapped` and `Three`,
whose coverage its backends find, and `ExtraFact`, which has a further usable
fact. A probe module confirms that in a named `CASE` step, `BY K` with `K`
the hypothesis `C = 0 => D = 1` does not prove `D = 1`, while
`BY ONLY <1>1, K` proves `C = 0 => D = 1`, and that `QED OBVIOUS` does not use
named branches. In the unnamed form both the assumption and the assertion are
usable. The rejection regressions use `CONSTANT C, D`, `VARIABLE v` and the
goal `C = 0`. SANY reports the undeclared `x`, the forward `<1>2` and the
`<2>1` of a closed block as unknown operators. It warns on the repeated
`<1>1` and accepts the unnamed and `VARIABLE` forms. TLAPS proves the
unnamed step and fails on its QED. It fails on the `VARIABLE` step and QED
and on the repeated step, whose `C # 0` does not give `C = 0`. The profile
rejects all of those forms.
The
`tla2tools.jar` SHA-256 is
`936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`.
[SANY distribution](https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4)
