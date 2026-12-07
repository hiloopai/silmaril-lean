# Pass to reference: certified action lowering

Import `Silmaril.Logic.Temporal.TLA.PassReference.Thms`. This is the third
slice of row 14 of the [semantic coverage ledger](tla-semantic-coverage.md#dependency-ordered-backlog),
after [alpha-renaming](tla-alpha-renaming.md). It narrows the gap between the compiled
action lowering and the proven models. A total, kernel-visible certificate
check binds the compiled lowering's output to the resolved input it came from.
A general theorem says that every certified output denotes the reference
meaning of that input.
[Definitions](../../Silmaril/Logic/Temporal/TLA/PassReference/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/PassReference/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference.lean) ·
[Clients and controls](../../Silmaril/Logic/Temporal/TLA/PassReference/Examples.lean) ·
[SANY oracle](../../scripts/tla-pass-reference/check.py)

## What is checked

`DataElab.Endpoints.lowerAction` is private compiled code. Before this slice,
the kernel only compared its outputs with a model on fixtures. Now:

- **The resolved input.** `Input.ofRegistry registry id` reads, from the
  resolver's `CheckedRegistry`, the definition that the lowering selects. It
  takes a declared nullary operator whose parsed body is a definition unit, as
  `DataElab.definitionBody` does. The result is an `Input`: the home site, the
  parsed body, and the module's reference table and binding records.
- **The admitted fragment, construct by construct.** `Shape.ofSurface` reads
  the parsed body's shape: a name with no arguments, a postfix, a prefix, an
  infix, or a LET with one nullary definition. Anything else is `none`. The
  meaning of each node comes from the resolver's reference at its site, not
  from its spelling:
  - Names: `TRUE`, `FALSE`, a variable, a constant, or a LET binder in the
    environment.
  - Operators: prime, `\lnot`, `=`, `/=`, `\land`, `\lor`, `=>` and `\equiv`.
  - `Input.lower` restates the lowering on this fragment: sites `.operand i`,
    `.letDecl 0, .body` and `.body`; a flexible read per variable; a rigid read
    per constant the signature does not admit; a LET use expanded to its
    definition lowered at its home; the prime node's site.
- **The reference meaning.** `Input.denote B rigid env site shape` gives a
  value for each pair of current and next flexible assignments:
  - variables read the current assignment, constants read `rigid`, and prime
    reads its operand at the next assignment;
  - the operators reuse the data semantics' own Boolean primitives:
    `Booleans.ofProp`, `Logic.eval` and the negation policy;
  - LET binders take their meaning from an explicit environment.
- **The certificate.**
  - `Input.certifies input term` holds when `Input.lower` of the input is
    exactly `term`. The comparison is `Term.sameCore`, a structural equality on
    the fragment's terms.
  - `CertifiedAction registry signature id` packages a compiled action with the
    selected input, the proof that the registry selects that input, and the
    proof that the check passed.
  - `lowerActionCertified` runs the compiled `Endpoints.lowerAction`, then
    `certify`. It returns the compiled result unchanged, with a certificate or
    `none`.

## Theorems

These hold for every input, environment pair and shape, not only for fixtures.

| Theorem | Statement |
| --- | --- |
| `Input.lower_denote` | If `Input.lower env site shape = some term` and the two LET environments agree (`Agrees`), the reference meaning exists and `term` evaluates to it. This holds at every rigid assignment, current and next flexible assignment and witness assignment, under every data, Boolean and external interpretation. |
| `Input.certifies_denote` | A term the check accepts evaluates to the input's reference meaning. |
| `CertifiedAction.eval_denote` | A certified compiled action evaluates, at every endpoint valuation, to `denoteDefinition` of the registry and definition. |
| `lowerActionCertified_fst` | The certified entry point's compiled result is exactly `Endpoints.lowerAction`'s, including its diagnostics. |
| `Term.sameCore_eq` | The structural comparison is sound. |

The proof is by induction on the shape: one case per construct, plus one for
the environment seam. It uses only `propext`, `Classical.choice` and
`Quot.sound`.

## Clients

```tla
---- MODULE LetPrime ----
VARIABLES x, u
Next == (LET y == x IN y = u)' /\ x # u
====
```

`LetPrime` is the unchanged fixture of [alpha-renaming](tla-alpha-renaming.md).

```tla
---- MODULE PassReference ----
CONSTANT c
VARIABLES x, u
Next == LET y == x IN (y' = u /\ ~(x = c)) \/ (u' # u => FALSE)
====
```

`PassReference` adds a constant, `~`, `\/`, `=>`, `FALSE`, and primes inside a
LET body. At elaboration time, the parser, `resolveWith .levelSyntax` and
`lowerActionCertified` run on the source text. The compiled path issues a
certificate for both clients and for the moved-prime reading
`(LET y == x IN y' = u) /\ x # u`. `by_elab` quotes each certificate's input
and the compiled action. The kernel then:

- decides `input.certifies action.term`;
- derives the meaning through `Input.certifies_denote` from the reference
  denotation, not from the compiled term. `LetPrime` holds iff
  `x' = u' ∧ x ≠ u`. The moved-prime reading holds iff `x' = u ∧ x ≠ u`.
  `PassReference` holds iff `(x' = u ∧ x ≠ c) ∨ u' = u`. These hold in every
  interpretation.

## Controls

- **Binding identity.** The check rejects the compiled action against an input
  whose reference table points one use elsewhere: the LET use or `x` at `u`,
  or the client's `c` at the variable `u`.
- **Priming.** A term with the prime removed is rejected, and so is a term
  whose prime carries another site. The original and moved-prime certificates
  do not cross. A concrete endpoint condition separates the two meanings.
- **Input.** The same reference table with the moved-prime body is rejected,
  and so is the same input with another home site.
- **Output.** A flipped `#` and a swapped variable are rejected.
- **Defaults outside the fragment.** These compiled checks show that the
  default behavior is unchanged:
  - `x \in {u} /\ x' = u`, and `Next == Inc /\ x # u` with `Inc == x' = u`,
    lower exactly as `lowerAction` lowers them and get no certificate;
  - the unprimed LET keeps its `wrongLevel` diagnostic.
- **Mutations.** Each of these made the build fail: changing a stated meaning,
  flipping a control's expected verdict, mapping `=` to `/=` in the operator
  table, reading variables at the next assignment, or replacing the `\in`
  control's body with one the certificate admits.
- **Audit.** The axiom audit is transitive. It also checks that each client's
  meaning uses `Input.certifies_denote`.
- **SANY.** Pinned SANY (`bc1b506b…`) accepts all six source texts. It gives
  `Next` level 2 for the five action bodies and level 1 for the unprimed LET:
  `python3 -I scripts/tla-pass-reference/check.py --sany`, in a JDK 17 + Ant
  environment.

## Outside the theorem

- **Parser.** The theorem is about the parsed tree. The source text is not
  part of it.
- **Resolver.** The reference table and binding records are inputs. The
  theorem uses them as the meaning of names, and it does not show that they
  follow TLA+ scoping. [Alpha-renaming](tla-alpha-renaming.md) covers that on
  its fragment.
- **Level check.** The compiled `lowerAction` still selects action-level
  definitions. The certificate does not restate the selection.
- **Compiled lowering.** The lowering itself is not proved. Each output is
  validated against its input. A certificate built by compiled code relies on
  compiled evaluation of `certify`; the kernel re-decides the check only on
  the quoted clients.
- **Not admitted.** Imported variables (only the definition's own module's
  bindings are read), calls of other definitions, operator parameters, LET with
  several or parameterized definitions, junction lists, `IF`, `CASE`, sets,
  quantifiers, `UNCHANGED`, temporal operators, INSTANCE, and primitives
  admitted by the signature all get no certificate. Their compiled lowering is
  unchanged.
- No claim is made about the TLA+ language in general.

## Safety specifications

Import `Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms`. This extends the
certificate from one action to the compiled temporal formula of a basic safety
specification `Spec == Init /\ [][Next]_<<e₁, …, eₙ>>`, as
`DataElab.Temporal.lowerFormula` produces it.
[Definitions](../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/Spec.lean) ·
[Client and controls](../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Examples.lean)

### What is checked

- **The resolved input.** `SpecInput.ofRegistry registry id` reads the
  selected definition with `Input.ofRegistry`. `SpecInput.parts` then reads its
  body through the resolver's reference table:
  - the declaration identities of `Init` and `Next`;
  - that `/\` resolves to the built-in `\land` and `[]` to the built-in `[]`;
  - the subscript components at their sites (`.operand i` of a tuple, or the
    whole subscript).

  The input also records the module's nullary definitions, each as
  `Input.ofRegistry` reads it. They share the module's reference table.
- **Predicates, construct by construct.** `Input.checkPredicate` accepts a
  compiled predicate node when one of these holds:
  - it is a data leaf that is exactly `Input.lower` of its node: the action
    certificate's check, with no LET binder in scope;
  - it splits `\lnot` or a binary Boolean operator that the resolver resolved
    at that site, as the compiled lowering does;
  - it is a name that resolves to a module definition and no leaf, and it
    certifies against that definition's body at its home site.

  `SpecInput.checkDefinition` does this for `Init` and `Next`. Its expansion
  depth is bounded by the number of definitions.
- **The reference meaning.** `Input.denotePredicate` uses `Input.denote` for
  every node that the action fragment covers. Otherwise it applies the resolved
  operator to the operands' meanings with the same Boolean primitives, or it
  expands the definition. `safety B init next observation` is the Core formula
  `.conj (.state init) (.alwaysBracket next observation)`. State-level
  meanings read both endpoints at the same state, as
  `Predicate.toStatePred` does.
- **The certificate.** `SpecInput.certifies` accepts exactly a compiled form
  `.binary .and (.state p) (.alwaysBracket q obs)` that meets all three:
  - `p` certifies against `Init`;
  - `q` certifies against `Next`;
  - `obs` certifies against the subscript, component by component and with
    the same length.

  `CertifiedSpec` packages the compiled `CheckedFormula`, the selected input
  and both proofs. `lowerSpecCertified` runs the unchanged `lowerFormula` with
  its default options, then `certifySpec`.

### Theorems

These hold for every input, compiled form, interpretation and rigid
assignment.

| Theorem | Statement |
| --- | --- |
| `Input.checkPredicate_denote` | An accepted predicate evaluates to the node's reference meaning at every pair of flexible assignments and every witness assignment, if the definition expansion it relies on is sound. |
| `SpecInput.checkDefinition_denote` | The same for a module definition, by induction on the fuel. |
| `SpecInput.certifies_toFormula` | An accepted form is, as a Core `Formula`, exactly `safety` of the reference meanings of `Init`, `Next` and the subscript. |
| `CertifiedSpec.toFormula_eq` | A certified compiled formula is `denoteSpec` of its registry and definition. |
| `lowerSpecCertified_fst` | The compiled result is exactly `lowerFormula`'s, including its diagnostics. |
| `safety_sat_iff` | `safety` holds iff `Init` holds at the first state and each step is a `Next` step or keeps every subscript component's value (the Core box-action). |
| `safety_sat_iff_spec` | `safety` is the Core `Formula.spec` with a trivial liveness part. |
| `safety_invariant` | The Core invariance rule `Formula.spec_invariant`, read on `safety`. |
| `CertifiedSpec.sat_stutterInvariant` | A certified formula is stuttering invariant (`Formula.sat_stutterInvariant`). |

### Client

```tla
---- MODULE Rollback ----
CONSTANTS Clean, Dirty
VARIABLES mode, cur, saved
Init == mode = Clean /\ cur = saved
Write == mode' = Dirty /\ saved' = saved
Commit == mode = Dirty /\ mode' = Clean /\ saved' = cur /\ cur' = cur
Rollback == mode = Dirty /\ mode' = Clean /\ cur' = saved /\ saved' = saved
Next == Write \/ Commit \/ Rollback
Spec == Init /\ [][Next]_<<mode, cur, saved>>
====
```

`Write` leaves `cur'` unconstrained. `Narrow` is the same module with the
subscript `<<mode, cur>>`. At elaboration time, the parser,
`resolveWith .levelSyntax` and `lowerSpecCertified` run on both source texts and
issue certificates. The compiled certificate records `Init` and `Next` as units
2 and 6, three subscript components and six definitions. `by_elab` quotes each
certificate's input and the compiled form. The kernel then:

- decides `input.certifies form`, and that `SpecInput.parts` of the quoted
  `Spec` input gives the recorded `Init`, `Next` and subscript;
- derives each formula from `SpecInput.certifies_toFormula`, with the
  reference meanings computed by `rfl`. `Spec` holds iff
  `mode = Clean ∧ cur = saved` initially and every step is a `Write`,
  `Commit` or `Rollback` step or keeps `mode`, `cur` and `saved`. This holds in
  every interpretation;
- proves the protocol invariant `mode = Clean => cur = saved` through
  `safety_invariant`, assuming `Clean # Dirty`. The build fails without that
  assumption: with `Clean = Dirty`, `Write` can leave a clean state with
  `cur # saved`.

### Controls

- **Wrong tuple.** The `Rollback` and `Narrow` certificates do not cross, and
  a reversed subscript is rejected. Semantically, from a clean state, a step
  that changes only `saved` satisfies `Narrow`, violates `Rollback`, and breaks
  the invariant (`narrow_separates`).
- **Changed binding.**
  - These are rejected: `Init` and `Next` swapped, `Init` read as `Next`,
    `Init`'s `saved` retargeted to `cur`, the subscript's `saved` retargeted
    to `cur`, and `Write` and `Rollback` swapped in the definition table.
  - `SpecInput.parts` returns `none` when `/\` is retargeted to `\lor` or
    `[]` to `<>`. A retargeted `Init` gives the `Next` identity for both parts.
- **Priming.** `Write`'s `mode' = Dirty` with the prime removed, or with the
  prime's site moved, is rejected.
- **Stuttering.** These are rejected: an empty observation, which makes every
  step a stutter, and `[]Next` in place of the bracket. Repeating an `Init`
  state forever satisfies `Spec` (`rollback_stutter`).
- **Defaults outside the shape.** These compiled checks show that behavior is
  unchanged:
  - `Spec == Init /\ [][Next]_vars` with `vars == <<mode, cur, saved>>` keeps
    `lowerFormula`'s `unsupported tuple` diagnostic, because tuples are outside
    the core data fragment;
  - the reversed conjunction, the bulleted conjunction, an added `WF`, a
    state-predicate box and a box over an inline action all lower as before
    and get no certificate.
- **Mutations.** Each of these made the build fail:
  - dropping the leaf guard on expansion, the observation check or the
    operator equality from the checker;
  - making the reference negation the identity;
  - changing the reference formula;
  - fuel 1;
  - a changed stated `Rollback` meaning;
  - two flipped control verdicts;
  - removing the `Clean # Dirty` assumption;
  - reordering the fixture's tuple.
- **Audit.** The axiom audit is transitive and allows only `propext`,
  `Classical.choice` and `Quot.sound`. It also checks that each client's
  formula uses `SpecInput.certifies_toFormula`.
- **SANY.** Pinned SANY accepts all eight source texts. It gives level 1 to
  `Init` and `vars`, level 2 to `Write`, `Commit`, `Rollback` and `Next`, and
  level 3 to `Spec`. The check is the same `scripts/tla-pass-reference/check.py --sany`.

### Outside the theorem

- **The parser, the resolver and the level check.** As for actions: their
  outputs are inputs. The kernel re-checks `SpecInput.parts` only on the
  quoted clients. `SpecInput.ofRegistry` and the compiled `certify` run in
  compiled code.
- **The compiled formula lowering.** It is validated output by output, not
  proved. For example, the certificate does not show that the compiled code
  expands `Init` at its declaration site; it checks that the output equals the
  reference expansion.
- **Not admitted.**
  - Other spec shapes: bulleted or reversed conjunctions, fairness and other
    liveness conjuncts, `<>`, `ENABLED` and quantifiers.
  - A named subscript definition, which needs the collection fragment.
  - Definitions from other modules, and definitions with parameters.
  - Data-level calls of definitions inside an `=`.
  - Everything outside the action fragment.

  These get no certificate, and their compiled lowering is unchanged.
- No claim is made about the TLA+ language in general, and no verified
  compiler is claimed. This slice does not touch SQLite, Bags or the plain-BY
  and profiled proof scopes.

Still open in row 14: operator parameters, LET around hidden binders, and named
subscripts and liveness conjuncts in certified specifications.
