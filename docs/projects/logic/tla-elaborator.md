# Scalar and temporal TLA+ surface elaboration

Import [`Silmaril.Logic.Temporal.TLA.Elaborator.Thms`](../../../Silmaril/Logic/Temporal/TLA/Elaborator/Thms.lean).
`Elaborator.elaborate` takes a `Surface.Module`, an explicit list of available
standard-module identities, and a `Signature` giving the sort of every
`VARIABLE`. It returns a checked module or a `Diagnostic`. On a checked
module, select a nullary operator by its case-sensitive name.

- `statePredicate` accepts constant and state-level bodies. `stepPredicate`
  also accepts action-level bodies and reads state-level bodies at the source.
- `stateDenotation` and `actionDenotation` return the corresponding General
  TLA denotations. Kernel predicates also provide executable decisions.
- `temporalFormula` selects a checked temporal operator. Call
  `toFormula signature.noRigid` for its standalone TLA formula on the same
  typed valuations.
- `signature.scope` indexes a state coordinate by its name and a proof that
  `signature.lookup name = some sort`. `signature.noRigid` supplies the empty
  outer rigid environment. Literal-set witnesses extend that environment
  locally and are shared by both endpoints of an action.

[Surface AST](../../../Silmaril/Logic/Temporal/TLA/Surface/Defs.lean) · [Semantic kernel](tla-semantic-kernel.md)

## Checked fragment

| Surface form | Rule |
|---|---|
| `VARIABLE` groups | All and only declared names need a caller-supplied `Int` or `Bool` sort. State coordinates range over the full Lean carrier. |
| Nullary identifier definitions, including `LOCAL` and aliases | Each body sees only preceding declarations and the resolved standard environment. `LOCAL` names can be selected inside this same module. Bodies may have scalar results, and selected predicates must have Boolean results. |
| First-order identifier definitions `F(p, q) == body` | See [first-order definitions](#first-order-definitions). |
| Scalar literals and references | Natural numerals denote integers. `TRUE` and `FALSE` are built-in Boolean names. A variable, bound name, parameter, or previously defined nullary operator is referenced without arguments or selectors. A previously defined first-order operator is called with exactly its arity. |
| Scalar operators | `=` and `#` require matching sorts. Boolean negation, conjunction, disjunction, implication, equivalence and nonempty junction lists require Boolean operands. Integer unary minus, `+`, `-`, `*` and order comparisons require the `Integers` import. Infix synonyms of supported operators follow SANY. |
| `IF … THEN … ELSE …` | The test is Boolean and branches have the same scalar sort. Both branches are checked, and all three subexpressions contribute to expression level. |
| `e'` | `e` is at most state level. Priming reads the entire expression at the target and produces an action-level expression. Another prime on that result is rejected, including through aliases. |
| `\E name \in { … } : body` | One fresh rigid name, one nonempty set enumeration, and a Boolean body. Elements have one sort and are natural numerals, unary minus on numerals with `Integers`, or Boolean literals. |
| `a := b` | With the verified identity of the pinned `Apalache` library supplied and `Apalache` named in `EXTENDS`, this is same-sort equality. Either operand may be any supported expression. |

The checker visits every unit, including unused definitions. It reports
conflicting names, including conflicts with built-ins and imported public
names, rejects arguments on nullary references and checks call arity. Definition-body errors
carry the enclosing definition name. The parser is responsible for producing
lexically valid identifiers and the AST shapes in its grammar contract.

Unsupported forms include `ASSUME`, `CONSTANT`, `RECURSIVE`, `INSTANCE`,
submodules, proof units, symbolic definitions, operator parameters, `LAMBDA`
and operator actuals, action-level actuals, qualified references, `LET`, strings, decimals, nonliteral or empty
quantifier domains, other quantifier forms, functions, first-class tuples,
sequences and records. `EXCEPT`, `@`, `ENABLED` and `UNCHANGED` are also outside
the source fragment.

`:=` denotes a constraint on one fixed pair of valuations. For example,
`x' := y /\ y' := x` reads both right-hand sides at the source. A coordinate
omitted from the action is unconstrained at the target. Selecting a step
predicate always returns its raw relation. Clients can construct a decidable
bracket with `Kernel.Predicate.bracket` given their own observation.

## First-order definitions

`F(p1, ..., pn) == body` with `n >= 1` distinct identifier parameters of arity
zero is admitted. If `n > 8` (`maxParameters`), the body must also be in the
inferred fragment (see [Parameter sorts](#parameter-sorts)). The definition and
every call are checked as follows.

| Rule | Check |
|---|---|
| Same module, nonrecursive | The body sees its parameters and the declarations before it. `F` is not in its own scope, so recursion and forward references are unknown names. Parameters are fresh against that scope and `F`, and are not visible after the body. |
| Checked when declared | The body must elaborate with its parameters as fresh rigid names for some assignment of `Int` and `Bool`. An unused definition is therefore checked, not dropped. The error for the all-`Int` assignment is reported. |
| Parameter sorts | Up to 8 parameters: the body is accepted exactly when one of the `2^n` sortings elaborates. Above 8: the body must be in the inferred fragment and must elaborate at the inferred sorting or at all-`Int`. Otherwise the definition is refused with `definition with more than 8 parameters`. |
| Exact arity | A call `F(e1, ..., en)` supplies exactly `n` expression actuals. A bare `F`, a call with another arity and selecting `F` as an operator are `arityMismatch`. `LAMBDA` and operator actuals are rejected. |
| Level | Each actual is a scalar of at most state level, elaborated at the call. An action-level actual is `actionArgument F`. The call's level is the body's level, so a prime on an action-level call is still `primeOfAction`. |
| Meaning | The body is elaborated in its definition scope with each parameter bound to its actual's meaning. A primed parameter is the primed actual, so `bump(a) == a' = a + 1` makes `bump(x)` mean `x' = x + 1`. A body may also be a temporal formula or a tuple, as for nullary definitions. |
| No capture | Nothing is substituted syntactically. A body's own binders and free names are resolved in its definition scope, so binders at the call cannot capture them. |

Errors inside a call's body are wrapped in `inDefinition F`. Each call
elaborates the body again, so the work grows with nested calls as with
inlining. [Examples](../../../Silmaril/Logic/Temporal/TLA/Elaborator/Examples.lean)
check calls with constant and state actuals, a primed parameter, a capture
control and each refusal by kernel reduction.

### Parameter sorts

[`SortConstraints`](../../../Silmaril/Logic/Temporal/TLA/SortConstraints/Defs.lean)
is a typing abstraction that does not depend on the elaborator. `n` parameters
take sorts from a finite list, under constraints `fixed i s` (parameter `i` has
sort `s`) and `same i j` (parameters `i` and `j` have the same sort).

- **Reference:** `admissible all n cs` enumerates the `all.length ^ n` assignments
  and keeps those that satisfy every constraint.
- **Solver:** `solve all n cs` narrows each parameter's domain until nothing
  changes. It then picks, for each parameter, the first sort of `all` left in its
  domain, and checks that choice against the constraints. Free parameters
  therefore get `Int`, the first sort.
- **Proofs** ([Thms](../../../Silmaril/Logic/Temporal/TLA/SortConstraints/Thms.lean)):
  - `solve_sound`: a returned assignment is in `admissible`;
  - `solve_complete`: if `admissible` is nonempty, `solve` returns an assignment;
  - `solve_isSome_iff` and `decideAdmissible` combine the two.
- **Audit:** [Examples](../../../Silmaril/Logic/Temporal/TLA/SortConstraints/Examples.lean)
  checks small cases by kernel reduction, compares them with enumeration, and runs
  a transitive axiom audit (only `propext`, `Classical.choice`, `Quot.sound`).

The elaborator uses the solver for admission:

1. **Inference.** A syntactic pass over the body produces constraints. Its
   fragment covers:
   - parameters, variables, nullary definitions, `TRUE`/`FALSE` and numerals;
   - unary `-` and `~`, `=`/`#`/`:=`, the Boolean connectives, `+ - *` and the
     integer comparisons;
   - primes, `IF`, junction lists, and `\E x \in {literals}`;
   - at the definition level: `[][A]_e`, `WF`/`SF`, temporal conjunctions and
     tuples.

   Calls to other parameterized definitions, and every other form, are outside
   the fragment. Calls are excluded because a callee may admit several sortings.
2. **Up to 8 parameters.** If the inferred sorting is one of the `2^n` sortings
   and the body elaborates at it, the definition is admitted. Otherwise admission
   tries every sorting, as before. So the result, including the reported error, is
   exactly that of the full search. Typically one elaboration replaces up to 256.
3. **Above 8 parameters.** Inside the fragment, the body must elaborate at the
   inferred sorting or, failing that, at all-`Int`. The all-`Int` error is
   reported, as in the bounded case. Outside the fragment, and for malformed
   parameter lists, the definition is still refused with
   `definition with more than 8 parameters`.

The pass only proposes a sorting, and admission always elaborates the body. So
the inference can only refuse a body with more than 8 parameters that some other
sorting would accept. It cannot admit a body that elaboration rejects. This is not
a general TLA+ typing: there are only two scalar sorts, and the inference does not
follow calls.

#### Verified scalar inference

Scalar positions go through a verified core,
[`SortInference`](../../../Silmaril/Logic/Temporal/TLA/SortInference/Defs.lean),
which does not depend on the elaborator either. Its expressions are generic in
the sort type: `param i`, `known s` (a literal, rigid typed identifier, variable
or nullary scalar definition), `stop` (a position that cannot be sorted),
operators with fixed operand and result sorts (`unary`, `binary`), `eq`, `ite`,
and `after first rest` (`rest`, where `first` must also be sorted).

- **Reference:** the inductive judgment `HasSort assignment e s`: under the
  assignment of sorts to parameters, `e` has sort `s`. `stop` has no rule.
- **Generator:** `generate e` walks `e` once, left to right, and emits `fixed`
  and `same` constraints, with a term for `e`'s sort. It stops on a clash of
  known sorts or at a `stop`.
- **Proofs** ([Thms](../../../Silmaril/Logic/Temporal/TLA/SortInference/Thms.lean)),
  for every assignment whose length covers `e`'s parameters (`e.Scoped`):
  - `constraints_preserve`: if `e` has sort `s`, every constraint holds and the
    returned term denotes `s`;
  - `constraints_reflect`: if every constraint holds, `e` has the sort the term
    denotes;
  - `constraints_error`: if generation stops, `e` has no sort under any assignment;
  - `generate_run_ok`/`generate_run_error`: the same, after earlier constraints,
    which is how the elaborator accumulates several positions;
  - `mem_admissible_constraints`: the constraints' `admissible` assignments are
    exactly the enumerated assignments under which `e` has a sort; so
    `solveExpr_sound` and `solveExpr_complete` follow from the solver's laws;
  - `hasSort_unique`: a sort is unique.
- **Audit:** [Examples](../../../Silmaril/Logic/Temporal/TLA/SortInference/Examples.lean)
  checks, by kernel reduction and by the laws above, parameters shared through
  nested `IF`/`=`/`/\` (exactly one of 32 assignments sorts the expression), a
  conflicting candidate refuted by preservation for every assignment, both stop
  reasons, and runs a transitive axiom audit.

The elaborator's inference for a scalar position is, by definition,
`SortInference.generate` on a projection `projectExpr` of the surface expression.
The projection resolves names (rigid `\E` binders, then parameters by position,
then the definition scope), maps each operator spelling to its operand and result
sorts, drops primes, turns `\E x \in {literals}: body` into a Boolean `unary`
over `body`, and junction lists into `after` chains. An unknown infix operator
becomes `after left (after right stop)`, and every other form a `stop` at its
own position, so generation visits positions in the same order as the #9348 pass.

**Conservativity.** The refactor keeps the old constraint lists, their order and
the reported stop. All existing elaborator examples pass unchanged. A
differential harness (kept outside this repository) compared the old and new
passes on all 1,248,432 surface expressions of a two-level closure over
parameters, `TRUE`, numerals, unknown names and binders under `-`, `~`, prime,
both `\E` forms, empty and singleton junctions, `=`, `+`, `<`, `/\`, an unknown
operator, junction lists and `IF`: equal results everywhere (51,445
successes, 313,531 conflicts, the rest outside). Replacing the unknown-operator
projection by a bare `stop` makes 28,680 of them differ.

**Gaps.** What is proved is the bridge from the projection to its constraints.
Not proved, and documented here instead:

- *Projection against native elaboration.* There is no theorem that a body that
  `elabExpr` accepts at sorting `σ` with sort `s` has `HasSort σ (projectExpr …) s`.
  The elaborator's checked types, scopes and `elabExpr` are module-private,
  and its names are resolved through weakened scopes. Admission does not need
  it: it always elaborates the body.
- *Scoping.* `projectExpr` yields `param i` only for `i` returned by
  `parameters.idxOf?`, so its result is scoped by `parameters.length`; this is
  by construction, not a stated theorem.
- *Definition level.* `[][A]_e`, `WF`/`SF`, top-level and temporal
  conjunctions and observation tuples are handled by an unverified pass above
  the core. It calls the core for each scalar position (`A`, the observation
  components, scalar conjuncts). A body that is only a scalar expression other
  than a conjunction or a name goes entirely through the core.
- Calls to parameterized definitions, `LET`, `CHOOSE` and other forms stay
  outside the fragment; there are still only two scalar sorts.

Calls are unchanged: each call elaborates the body at its actuals' meanings,
whatever the number of parameters. The examples under "More than `maxParameters`
parameters" check a
10-parameter definition (8 `Int`, 2 `Bool` linked by `=`) at its calls, a
10-parameter one whose sorts are shared through nested `IF` and `=` (the surface
form of the core's `nested` regression), and a 12-parameter one with free
parameters. Their mismatch controls cover:
- at a call: a wrong-sort actual and a wrong arity;
- at a declaration: a parameter used at both sorts, directly and through `=`, and
  a body with no sorting, and a conflicting candidate through `IF` and `=`;
- refusals that keep the old diagnostic: malformed parameter lists and a body
  outside the fragment.

## Temporal definitions

`Spec == Init /\ [][Next]_vars` is checked compositionally. The checker
also accepts explicit `WF_vars(Next)` and `SF_vars(Next)`, including repeated
clauses and clauses with distinct actions or observations. The names are
ordinary nullary references in declaration order. They can refer to `LOCAL`
operators within the module. `Init` and `Next` need no special spelling.

| Surface form | Rule |
|---|---|
| `[][A]_e` | `A` must be a scalar Boolean expression of at most action level. A state predicate used as `A` reads the source. Each consecutive pair must satisfy the raw action or preserve `e`. |
| `WF_e(A)` and `SF_e(A)` | Same action and observation checks as for `[][A]_e`. Apply standalone TLA WF or SF to that raw action and that observation. A visible step satisfies `A` and changes `e`. Enabledness asks whether there is such a target anywhere in the typed state space. |
| `e` in a subscript | A checked scalar expression of at most state level, or a nonempty flat tuple of such expressions. A nullary definition such as `vars == <<x, y>>` can name the tuple. Tuple equality compares every component in order, including mixed `Int` and `Bool` components. A tuple listing every variable observes the full state. |
| Boolean conjunction and aliases | Binary conjunction and conjunction lists can compose temporal expressions and scalar state predicates. A state predicate in a formula reads the current instant. A raw action in a temporal conjunction is rejected. A nullary alias preserves the referenced value's level. |

Each bracket or fairness clause uses the subscript written on that occurrence.
Omitting a coordinate from a subscript allows a bracket step that changes it
while preserving the observation. Fairness is introduced only by explicit WF
and SF clauses. The semantic characterizations expose observation equality in
bracket steps, eventual continuous visible enablement for WF, and recurrent
visible enablement for SF. [TLA definitions](tla.md) ·
[Elaborator theorems](../../../Silmaril/Logic/Temporal/TLA/Elaborator/Thms.lean)

The temporal fragment ends at these constructors and aliases. Bare brackets,
angle actions, `[]` over another form, `<>`, temporal disjunction, negation,
implication and temporal quantification are rejected. Scalar comparisons,
primes, conditionals and quantifiers cannot embed temporal or tuple values.
The next widening can add new checked formula constructors and lower them to
TLA in `TemporalFormula.toFormula`. It must preserve the scalar level checks
at actions and observations.

## Resolving imports

The caller attests that each permitted `StandardModule` identity resolves to
the corresponding library in the [pinned Apalache distribution](https://github.com/apalache-mc/apalache/releases/tag/v0.62.4).
The caller handles search paths and checks that local files do not replace
these libraries. The elaborator checks that every `EXTENDS` name has a supplied
identity and that no import is repeated or names the source module itself.
Only the listed `EXTENDS` entries participate in name lookup.

`Integers` provides the integer operations, including those exported through
its `Naturals` dependency. `Apalache` provides `:=` through its definition
`__x := __e == __x = __e`. Its `LOCAL INSTANCE Integers` does not provide
arithmetic to importing modules. The other supported imports are `Sequences`,
`FiniteSets`, `TLC` and `Variants`. Their exported identifiers are reserved
when imported, and their operators have no denotations in this fragment.
The pinned libraries have distinct public names in this profile. User-defined
libraries and standalone `EXTENDS Naturals` are outside this resolver.

[Apalache definition](https://github.com/apalache-mc/apalache/blob/7954daf7563a69cce9d0b89c8542e40bf46f7c6e/src/tla/Apalache.tla) · [Distribution checksum and fixture provenance](../../../tests/semantics/tla-quint/README.md)

## Parser integration and checks

Use the unmodified [BoundedCounter](../../../tests/semantics/tla-quint/BoundedCounter.tla)
and [BitPair](../../../tests/semantics/tla-quint/BitPair.tla) exports. Pass the
parser's `Surface.Module` directly to the bridge and supply the following
arguments, after resolving the standard libraries as described above.

| Export | `Signature` | Initial / step operators |
|---|---|---|
| BoundedCounter | `[("n", .int)]` | `q_init` / `q_step` |
| BitPair | `[("x", .int), ("y", .int)]` | `q_init` / `q_step` |

The parser should keep all six `EXTENDS` names, declaration order and nullary
operator bodies. Keep `:=` as `Expr.infix (.symbol ":=")`, prime as
`Expr.postfix .prime`, and `TRUE` and `FALSE` as ordinary zero-argument
identifier references. BitPair's existential is `Expr.rigidQuant .exists`
with one bounded group whose `.names` contains `flip` and whose domain is
`Expr.setEnum`. Parentheses need no separate node. The type comments are
outside the surface tree. The signature in the table supplies their sorts
explicitly.

```lean
def elaborateQuint
    (source : Silmaril.Logic.Temporal.TLA.Surface.Module)
    (signature : Silmaril.Logic.Temporal.TLA.Elaborator.Signature) :
    Except Silmaril.Logic.Temporal.TLA.Elaborator.Diagnostic
      (Silmaril.Logic.Temporal.TLA.Kernel.StatePredicate signature.scope ×
        Silmaril.Logic.Temporal.TLA.Kernel.StepPredicate signature.scope) := do
  let checked ← Silmaril.Logic.Temporal.TLA.Elaborator.elaborate
    [.integers, .sequences, .finiteSets, .tlc, .apalache, .variants] signature source
  return (← checked.statePredicate "q_init", ← checked.stepPredicate "q_step")
```

Use the state domains and ordering from [oracle.json](../../../tests/semantics/tla-quint/oracle.json)
with `Kernel.Bounded.initials` and `Kernel.Bounded.transitions`. The kernel
adequacy theorems `mem_initials` and `mem_transitions` relate these computed
lists to the General TLA denotations on the supplied domain. The Lean examples
check complete lists for both handwritten ASTs, prove their raw step equations
for arbitrary integer coordinates, and check a Boolean module where an
unconstrained target coordinate stays free. The public source-lift theorem
connects the two selection modes for every successfully selected state
predicate.

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.Elaborator.Thms \
  +Silmaril.Logic.Temporal.TLA.Elaborator.Examples
```

[Lean regressions](../../../Silmaril/Logic/Temporal/TLA/Elaborator/Examples.lean)
cover scalar AST-to-denotation behavior and rejection cases. The
[source import guide](tla-quint-import.md) covers the native parser path on
intact Quint export files and a checked temporal example. General TLA+
source-language correctness remains open.
