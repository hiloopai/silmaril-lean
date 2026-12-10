# TLA+ expression levels

Import `Silmaril.Logic.Temporal.TLA.Resolution.Levels.Defs`. First resolve the
module graph, then call `Levels.check checkedRegistry externalLevels`. The
check visits every reachable module and every supported body, including unused
definitions. Success classifies syntax by level and records the constraints on
calls with expression and operator arguments.

`Resolution.resolveWith .levelSyntax registry root` binds the additional syntax
used by intact HourClock and ACP_SB. The default `Resolution.resolve` uses the
core profile. The extra profile covers square and angle action brackets, ENABLED,
UNCHANGED, action composition, always, eventually, fairness, leads-to, guarantees
and anonymous
expression theorems with no proof.
A theorem statement receives a level at its body site and does not introduce a
binding or evidence of a theorem.

[Level interface](../../../Silmaril/Logic/Temporal/TLA/Resolution/Levels/Defs.lean) ·
[Binding paths](tla-module-resolution.md) · [Pinned HourClock fixture](../../../tests/semantics/tla-parser/check.py)

## Levels and signatures

A `LevelTerm` is the maximum of a fixed floor and the levels of the formal
binding IDs in its dependency list. A nullary closed body has no dependencies.
A variable contributes state level. A rigid quantified or function binder and
a nullary CONSTANT contribute constant level. A declared first-order CONSTANT
operator takes the maximum of its argument levels. A definition's expression
formals start at constant level when checking the body and contribute
symbolically to the result and requirements.

| Syntax | Operand constraints and result |
| --- | --- |
| Prime | Operand at most state, result action, including when the operand is constant. |
| ENABLED and UNCHANGED | Operand at most action or state, respectively. The result is state or action, respectively. |
| Square and angle action brackets | Body at most action, subscript at most state, result action. |
| Action composition `\cdot` | Both operands at most action. The result is action even for constant operands, as in pinned SANY. INSTANCE replay rejects it, as it rejects ENABLED. |
| Always and eventually | Result temporal. An action operand requires a direct square bracket for always or a direct angle bracket for eventually. |
| Weak and strong fairness | Subscript at most state, action at most action, result temporal. |
| Leads-to and guarantees `-+->` | Both operands may be constant, state or temporal, result temporal, as in pinned SANY. INSTANCE replay rejects `-+->`, as it rejects ENABLED. |
| Negation, logical binary operators and junction lists | Result is the operand maximum. Conjunction, disjunction, implication and equivalence reject a mix of action and temporal operands. |
| Equality, set operators, tuples, indexing, record selection, set maps, set filters and CHOOSE | Operands at most action, result is their maximum. |
| IF, CASE and record constructors | Operands up to temporal, result is their maximum. Record sets cap operands at action. |
| EXCEPT | Base, index arguments and right-hand sides at most action, result is their maximum. Each `@` joins the preceding updated base and its own selector. |
| Flexible quantifiers `\EE` and `\AA` | Bound names have state level. The body must have constant, state or temporal level. The result has temporal level. The non-action requirement survives substitution of formal arguments. |
| Rigid quantifiers and anonymous function constructors | Body up to temporal. Domains are at most action and contribute to the result maximum. A temporal quantified body additionally requires domains at most state. |
| Anonymous module `ASSUME` | Body at most constant. The result is annotated at the original unit's `.body` site. |

An anonymous module assumption uses the pinned SANY level-zero rule. An
assumption may be false. The level pass classifies its expression, and data
lowering can expose its truth as an explicit obligation on the interpretation.
[Pinned SANY `AssumeNode.levelCheck`](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/AssumeNode.java#L87-L107) ·
[Assumption lowering](../../../Silmaril/Logic/Temporal/TLA/DataElab/Assumptions/Defs.lean)

Named built-ins have explicit positional signatures. Their ceilings and
weights follow the pinned SANY table, with the additional structural checks
above. For flexible quantifiers, the pinned SANY table sets a temporal
ceiling on the operand and a fixed temporal result. The non-action condition
and the bound variable level follow the explicit rule in §17.2. For every
signature-only operator in the reachable graph, the caller
must supply an `ExternalSignature` keyed by its exact `BindingId`. It specifies
a result floor, a maximum for each argument, and whether each argument
contributes to the maximum. The checker validates the identity and arity of
each supplied signature. Attest the standard-library signatures against the
same artifacts used to build the registry. Parsed libraries instead get
summaries from their definitions. For example, the pinned parsed `Naturals`
defines both `+` and `..` with constant floors and two contributing operands
capped at action.

[Specifying Systems, §§16.2 and 17.2](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=340) ·
[Pinned SANY built-in table](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/BuiltInOperators.java#L80) ·
[Pinned standard module](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla)

## Calls, LET and evaluator handoff

- `CheckedLevels.expressionAt site` returns the expression's `LevelTerm` at a
  resolver path. `CheckedLevels.operatorAt id` returns a declared operator's
  `OperatorSummary`, including a LET definition and any captured formals.
  Use `LevelTerm.eval` to supply actual levels for symbolic dependencies.
- For expression-only signatures, `OperatorSummary.instantiate` substitutes positional actual levels into the
  result and the residual requirements. It preserves dependencies on captured
  formals. Use `Condition.holds` with levels for the remaining dependencies.
  `maxArgumentLevels` reports the independent upper bounds. Relational
  requirements, including the mixed action/temporal guard, remain in
  `requirements`. A failed source call includes its own site and the site
  where the requirement originated, including through an import.
- Every operand is checked, including operands whose levels contribute no
  weight. For example, `Ignore(x) == TRUE` can return level zero when given a
  legal action expression. `P(x) == x'` returns action level and constrains its
  actual to at most state. `Ignore(P(x))` keeps that constraint on `x`.
- The LET result is the body result. All local definitions are checked.
  Requirements on captured formals survive even if the local operator is
  unused, with its own local formals at the definition's constant baseline.
  Calls to that operator perform the full substitution. The implementation
  keeps summary bindings for inspection by identity, and name resolution
  restricts their visibility.
- Evaluators can select declarations using the checked levels and use the
  retained Surface syntax and reference tables for execution. The result
  does not supply a value interpretation, a temporal denotation, or a proof.

The level rules in *Specifying Systems* §17.2 apply to expressions after
resolving definitions. The checker preserves guarded applications across
first-order calls. In a scratch probe the pinned SANY frontend rejected
`v' /\ []v` for a variable `v` but accepted the same arguments passed through
`Mix(p,q) == p /\ q`. The checker rejects both. SANY also accepted an action-level
LET directly under always, because its check is guarded by semantic node
kind. The direct-bracket rule here rejects that case. Probes also confirmed
the constant-prime result, unused LET capture constraints, and the
bounded-quantifier restriction.

[Pinned SANY application checks](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/OpApplNode.java#L1020) ·
[Pinned SANY LET level checking](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/LetInNode.java#L114)

## Operator arguments

The checker reads each operator slot's arity from the resolved binding. A
named or symbolic actual uses the resolver's operator-argument reference at
that slot. A lambda uses the resolver's formal IDs at its original argument
site. The actual must have the requested arity and expression-only slots.

An application of an abstract operator contributes the operator's own level
and all operand levels, as in SANY. The summary also records the positional
operand levels that the operator must admit. At a concrete call the checker
substitutes the actual's intrinsic level, obtained with its own formals at
level zero, and checks the actual's argument ceilings and residual
requirements at every abstract use. These uses can include fixed operand
levels, symbolic dependencies on other arguments and lexical captures.
Forwarding an abstract actual carries the requirements under the forwarded
binding ID. An actual's own body constraints are checked even for an unused
slot.

`OperatorSummary.operatorParameters` lists the operator slots with their
arities. `maxArgumentLevels` includes the ceilings on the operator slots
themselves. A residual `Condition.operatorApplication` requires an operator
summary to discharge it, so a plain level assignment cannot satisfy it.

The intact pinned `Sequences.SelectSeq` has a level-zero floor, and both
`s` and `Test` contribute and are capped at action level. The operand
`s[i]` requires `Test` to admit the level of `s` in its single argument.
The parsed-source gate checks those properties and the whole WriteThroughCache
root with its original dependency graph.
[Pinned SANY application rules](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/OpApplNode.java#L510-L650) ·
[Pinned SANY summary construction](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/OpDefNode.java#L1082-L1132) ·
[Source and SANY checks](tla-named-functions.md#checks)

## Scope and checks

Higher-order actuals with operator slots, qualified operator actuals, signature-only
operators with operator slots and modality actuals requiring direct operand syntax
remain outside the profile. The level pass fails when it cannot obtain or apply
the required summary. Nested modules, recursive and function-definition units,
proof steps, and named theorems and assumptions
remain outside the syntax profile. The separate
[INSTANCE profile](tla-module-instantiation.md) checks flexible existential bodies
under replay and retains their levels at the original sites for each instance
path. Action composition and guarantees stay outside replay. Flexible universal
quantification does too, unless `Levels.check` is called with `replayUniversal`, and
ENABLED unless it is called with `replayEnabled`. WF stays outside unless it is called with `replayWeakFair`, and SF
unless it is called with `replayStrongFair`. Proof-free
statement intake supplies only a level annotation. Terms are classified by level without
checking value domains or mathematical truth.

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.Resolution.Examples \
  +Silmaril.Logic.Temporal.TLA.Resolution.Levels.Examples
```

The regressions check first-order term and constraint propagation, lexical
captures, explicit library signatures, diagnostic provenance, and HourClock
statement and definition levels using the pinned source's unit bodies. With
the intact pinned files, the classifications are state for `HCini`, action
for `HCnxt`, and temporal for `HC` and the theorem statement.
The [intact ACP_SB regression](tla-acp-sb-resolution.md) checks every unit and
the levels of all 38 operators.

[Lean regressions](../../../Silmaril/Logic/Temporal/TLA/Resolution/Levels/Examples.lean)
