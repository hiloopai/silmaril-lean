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

## Quint safety exports

Import `Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs`. This connects
the safety certificate to an exact pinned Quint export, rather than a
hand-written module. [Definitions](../../Silmaril/Logic/Temporal/TLA/PassReference/Quint/Defs.lean) ·
[Regression](../../tests/semantics/tla-quint/ServiceCycle.lean) ·
[Quint import](tla-quint-import.md#a-certified-compiled-safe)

### The limiting constructs, and the addition

The easiest pinned export is
[ServiceCycle.tla](../../tests/semantics/tla-quint/ServiceCycle.tla) (SHA-256
`96b16281…`, Quint 0.34.0, Apalache 0.62.4). Its `safe == atStart /\ []([step]_phase)`
already has the certified shape. Every Quint export lies outside the earlier
fragment for three reasons:

- `EXTENDS Integers, Sequences, FiniteSets, TLC, Apalache, Variants`: the
  registry must link all six names;
- integer literals such as `phase = 0`;
- `phase' := 1`, Apalache's assignment.

The compiled `lowerFormula` already handles all three once `Apalache` is linked
to its definition: `:=` is expanded through `__x := __e == __x = __e` and
emits the same term as `=`. Before this change, the certificate rejected the
output. The addition is minimal:

- `Shape.numeral`: a literal lowers to `Term.numeral` and means
  `ops.numeral`. `Input.denote` and the reference functions built on it now take
  the data operations `ops`. The `Spec` theorems pass `I.data`.
- `Op.ofId` reads the declaration `apalacheAssign`, unit 0 of the reserved
  module `apalacheId`, as `=`. No other identity is read this way. A `:=` that
  resolves elsewhere stays outside the fragment.

The registry (`Quint.libraries`) contains:

- the one-unit Apalache excerpt `apalacheModule`. It is line 30 of
  [`src/tla/Apalache.tla`](https://github.com/apalache-mc/apalache/blob/7954daf7563a69cce9d0b89c8542e40bf46f7c6e/src/tla/Apalache.tla#L30)
  at `7954daf7…` (file SHA-256 `a9115b40…5cfac`) and its first unit. The
  whole file needs `LOCAL INSTANCE` and `RECURSIVE`, which are not part of this
  slice;
- the pinned integer signatures of `IntegerSource`, with their level
  summaries. Their operators are not admitted;
- empty signatures for `Sequences`, `FiniteSets`, `TLC` and `Variants`. A name
  from one of them fails resolution.

### What is checked

`tests/semantics/tla-quint/ServiceCycle.lean` (`make tla-import-check`):

- **Compiled.** The parser, `resolveWith .levelSyntax`, `lowerFormula` and the
  certificate check run on the exact bytes. `by_elab` quotes the certificate's
  input and the compiled form with the shared quoter
  [`Spec/Quote.lean`](../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Quote.lean).
- **Kernel, binding.**
  - `safe_certified` decides `certifies`.
  - `safe_parts` reads `Init` = `atStart` (unit 3), `Next` = `step` (unit 4)
    and the subscript `phase` from the quoted body. It also checks that the first
    `:=` resolves to `apalacheAssign`.
  - `safe_input_tree` proves by `rfl` that the selected body and all nine
    recorded definitions, with their homes, are the units of `tree`. The
    existing parser `#guard` matches `tree` against the bytes, and the native
    importer elaborates `safe` from it.
- **Kernel, meaning.**
  - `safe_formula`: the compiled formula is `safety` of the reference
    meanings, through `SpecInput.certifies_toFormula`, in every interpretation.
  - `safe_invariant`: every behavior keeps `phase` at one of the four phase
    numerals, by `safety_invariant`.
  - `safe_map_iff`: with injective numerals, the formula holds on `τ.map encode`
    exactly when `τ` satisfies the reference `Init /\ [][Next]_id` over `Phase`.
  - `safe_agrees_native`: on those behaviors, the certified compiled formula
    holds exactly when the natively imported `safe` holds on `τ.map enc`, by the
    existing `safe_behaviors`.
- **Controls.**
  - Endpoint. The checked form is rejected against the resolved input of
    `safe == atStart /\ []([service]_phase)` (`Next` = unit 2). It is also
    rejected against `safe`'s input with `Next` read as `service` or `Init`
    read as `step`. The two certificates do not cross.
  - Guard. With `service == phase = 2 /\ phase' := 3`, both crossings are
    rejected.
  - `:=` retargeted to `/=` is rejected.
  - Stuttering and observation. An empty observation is rejected.
    `safe_stutter` accepts staying at `start` forever, and `safe_rejects_jump`
    rejects a `start → bypass` step that changes `phase`.
  - Compiled. A decoy excerpt `__x := __e == __x /= __e` at the pinned
    identity lowers to `/=` and gets no certificate. The pinned body at another
    identity also gets none. `weak` and `strong` lower as before with no
    certificate. The excerpt parses to `apalacheModule`.
  - Mutations. Each of these made the build fail: reading `:=` as `/=`,
    shifting the numeral meaning, and changing a stated guard.
- **Audit.** The file's transitive axiom audit covers the new theorems.

### Outside the theorem

- **Parser.** `Surface.Parser.parseModule` is `partial`. The compiled `#guard`
  that matches its output to `tree` is a test, not a kernel parse proof.
- **Resolver and registry.** The reference table and binding records in the
  quoted input are compiled outputs. The kernel re-reads `parts` and the `:=`
  target from them, but `SpecInput.ofRegistry` runs in compiled code. The
  excerpt and the empty signatures are attested links, as with the native
  importer's `Profile.quintApalache0624`.
- **Exporter.** The Quint exporter is unverified. These results cover the
  pinned `ServiceCycle.tla` bytes.
- **Lowering.** The compiled lowering is validated output by output, not
  proved.
- **Not covered here.** `weak` and `strong` get no safety certificate; the
  [fairness certificate](#fairness-conjuncts) below covers them.
  BoundedCounter (`<`, `+`), BitPair (`\E`, `IF`) and SQLite (`IF`, wider
  arithmetic) use constructs outside the fragment.

## Fairness conjuncts

Import `Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Thms`. This extends
the safety certificate to one fairness conjunct on the pinned export.
[Definitions](../../Silmaril/Logic/Temporal/TLA/PassReference/Fairness/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/PassReference/Fairness/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/Fairness.lean) ·
[Regression](../../tests/semantics/tla-quint/ServiceCycle.lean)

### The admitted shape

Exactly one definition body of the form

```
Fair == Safe /\ WF_e(A)        or        Fair == Safe /\ SF_e(A)
```

- `/\` resolves to the built-in conjunction;
- `Safe` is a name. It resolves to a definition of the same module that the
  unchanged safety certificate admits, `Init /\ [][Next]_sub`;
- `A` is a name resolving to a module definition, checked as `Init` and
  `Next` are, with the selected definition's reference table;
- `e` is a subscript of the fragment, a tuple or a single expression.

Anything else lowers as before and gets no certificate. This includes a
second fairness conjunct, fairness of an inline action, a `Safe` that is not a
certified safety definition, and fairness under INSTANCE replay
(`Form.fairnessFrom`). The safety API (`SpecInput`, `certifySpec`,
`lowerSpecCertified`, `Quint.lowerSafetyCertified`) is unchanged.
`Input.checkObservation_denote` is new in `Spec/Thms` and only exposes an existing proof.

### Definitions and theorems

- `FairInput.ofRegistry` reads the selected definition. Through the reference
  table it reads `Safe`, `A`, the kind and the subscript sites
  (`FairInput.parts`). It reads `Safe` with the unchanged
  `SpecInput.ofRegistry`.
- `FairInput.certifies` accepts exactly
  `.binary .and safe (.fairness kind p obs)`, where:
  - `safe` passes `SpecInput.certifies`;
  - `kind` is the parsed kind;
  - `p` passes `checkDefinition` against `A`;
  - `obs` passes `checkObservation` against `e`.

  `lowerFairCertified` runs the unchanged `lowerFormula` and then the check.
  `Quint.lowerFairCertified` is its counterpart for Quint exports.
- The reference meaning is `fairSpec = safety ∧ fairClause`. `fairClause` is
  the Core `Formula.weakFair` or `Formula.strongFair` of `A`'s meaning and the
  subscript meanings. Both Core operators test `ENABLED ⟨A⟩_e`. `fairEnabled`
  names that test: some successor valuation is an `A` step that changes the
  subscript (`fairEnabled_iff`).

| Theorem | Statement |
|---|---|
| `FairInput.certifies_toFormula` | An accepted form is `fairSpec` of the input's reference meanings, with its kind, in every interpretation. |
| `CertifiedFair.toFormula_eq` | A certified compiled formula is `denoteFair` of its registry and definition. |
| `fairSpec_sat_iff`, `fairClause_sat_iff` | Satisfaction is the safety part, plus `fairPremise kind (fairEnabled …)` implying recurrent `fairStep`s. `WF` needs the test from some point on and `SF` infinitely often. |
| `CertifiedFair.sat_iff` | The two above, composed. |
| `fairEnabled_raw` | The nonstuttering test implies the raw `ENABLED A`. The converse fails (control below). |
| `fairSpec_strong_weak`, `CertifiedFair.sat_stutterInvariant`, `lowerFairCertified_fst` | `SF` implies `WF`. Stuttering invariance. The compiled result is unchanged. |

### What is checked

`tests/semantics/tla-quint/ServiceCycle.lean` (`make tla-import-check`), on
the exact pinned bytes:

- **Compiled.** `weak` (unit 8) and `strong` (unit 9) get certificates. The
  quoter is [`Fairness/Quote.lean`](../../Silmaril/Logic/Temporal/TLA/PassReference/Fairness/Quote.lean),
  which reuses the safety quoters.
- **Kernel, binding.**
  - `weak_certified` and `strong_certified` decide `certifies`.
  - `fair_parts` reads `Safe` = `safe` (unit 6), `A` = `service` (unit 2),
    the single subscript component and the kinds from the quoted bodies.
  - `fair_input_tree` proves by `rfl` that the embedded safety input is the
    safety certificate's `safeInput`, and that the selected bodies are units 8
    and 9 of `tree`.
- **Kernel, meaning.**
  - `weak_formula` and `strong_formula`: the compiled formulas are `fairSpec`
    of explicit meanings, through the general theorem.
  - `weak_map_iff` and `strong_map_iff`: with injective numerals, on
    `τ.map encode` they hold exactly when `τ ⊨ Init /\ [][Next]_id /\ WF_id(Serve)`
    (resp. `SF_id(Serve)`). The enabledness step quantifies over every
    successor valuation, not only encoded ones.
  - `weak_agrees_native` and `strong_agrees_native`: they agree with the
    native `weak` and `strong` on `τ.map enc`, through `weak_behaviors` and
    `strong_behaviors`.
- **Controls.**
  - Weak versus strong. `bypass_weak_not_strong`: on the bypass cycle
    `start, ready, bypass, ready, …`, the certified `weak` holds and the
    certified `strong` fails (through the native `bypass_lasso`). The two
    certificates do not cross, and a flipped kind is rejected.
  - Raw versus nonstuttering enabledness. The mutated
    `service == phase = 0 /\ phase' := 0` is certified (`stutter_formula`).
    `stutter_raw_differs` shows three things at `phase = 0`: raw
    `ENABLED service` holds, `fairEnabled` does not, and the certified `weak`
    accepts staying at `start` forever. The same clause with the raw test
    (`weakFairWhen … (Action.enabled …)`) rejects that behavior.
  - Fairness action. `WF_phase(step)` reads the action as unit 4. Its
    certificate and `weak`'s do not cross, and a retargeted action is rejected.
  - Fairness subscript. The certificates of `WF_<<phase, phase>>(service)` and
    `weak` do not cross. An empty subscript is rejected, and so is an emptied
    observation. `weak_rejects_stuck` rejects staying at `ready` forever, while
    `unobserved_accepts_stuck` shows that the reference with an empty subscript
    accepts it.
  - Endpoint. With `safe == atStart /\ []([service]_phase)`, the embedded
    `Next` is unit 2 and the certificates do not cross. A `Safe` read as
    `atStart`, or the mutated safety input, is rejected. A changed `service`
    guard is rejected in both directions.
  - Compiled. These get no fairness certificate: `safe`; `weak` with
    `atStart` as its left conjunct; a second fairness conjunct; and fairness of
    an inline action.
  - Mutations. Each of these made the build fail: dropping the kind check,
    dropping the subscript check, and making `fairEnabled` raw. The failures
    are in the general proofs and in the controls.
- **Audit.** The file's transitive axiom audit covers the new theorems.

### Outside the theorem

Unchanged from the safety certificate:

- the parser is `partial`;
- the resolver's tables and `FairInput.ofRegistry` run in compiled code;
- the Apalache excerpt and the empty signatures are attested links;
- the compiled lowering is validated output by output;
- the Quint exporter is unverified.

These results cover the pinned `ServiceCycle.tla` bytes and the shape above
only.

Still open in row 14: operator parameters, LET around hidden binders, named
subscripts, fairness of inline actions in certified specifications, and
fairness under INSTANCE replay. Several fairness conjuncts are covered by the
next section.

## Finite fairness conjunctions

Import `Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms`. This
extends the one-clause certificate to a finite conjunction of fairness
clauses over a certified safety definition. The `Fairness` API above is
unchanged, and every one-clause certificate is also a `FairClauses` certificate
(`CertifiedFair.toFairClauses`).
[Definitions](../../Silmaril/Logic/Temporal/TLA/PassReference/FairClauses/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/PassReference/FairClauses/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/FairClauses.lean) ·
[Regression](../../tests/semantics/tla-quint/ServiceCycle.lean)

### Grouping, and the admitted shape

The parser has two ways of reading `/\`:

- **Infix.** `/\` is a left-associative infix operator
  (`Surface/Parser/Operators.lean`), so `S /\ F₁ /\ F₂` parses as
  `(S /\ F₁) /\ F₂`. Parentheses leave no node, so explicit left grouping is
  the same tree. `lowerFormula` turns every infix `/\` that resolves to the
  built-in conjunction into `Form.binary .and`. The result is a left-nested
  chain whose meaning is a nested Core `conj`.
- **Bulleted list.** A `/\` bullet list parses to `Expr.junction .conjunction`
  and lowers to `Form.junction`. Its meaning (`Form.junctionFormulaIn`) is a
  right-nested `conj` that ends in a trailing `TRUE`.

Only the infix chain is admitted. It extends the grouping of the one-clause
`Fairness` shape clause by clause:

```
Fair == Safe /\ F₁ /\ … /\ Fₙ        (n ≥ 1; each Fᵢ is WF_eᵢ(Aᵢ) or SF_eᵢ(Aᵢ))
```

- every `/\` resolves to the built-in conjunction;
- `Safe` is the leftmost conjunct. It is a name for a same-module definition
  that the unchanged safety certificate admits;
- each `Aᵢ` is a name for a module definition, and each `eᵢ` is a subscript
  of the fragment, as in the one-clause shape.

These lower as before and get no certificate:

- a bulleted `/\` list;
- right nesting, `Safe /\ (F₁ /\ F₂)`;
- `Safe` anywhere but leftmost;
- a state conjunct or a disjunction between or among the clauses;
- an inline fairness action;
- `Safe` alone;
- fairness under INSTANCE replay.

### Definitions and theorems

- `FairClause` is one resolved clause: its kind, its action identity and its
  subscript sites. `FairClausesInput.parts` reads the chain through the
  reference table (`FairClausesInput.chain`) and lists the clauses in source
  order. `FairClausesInput.ofRegistry` reads `Safe` with the unchanged
  `SpecInput.ofRegistry`.
- `FairClausesInput.certifies` walks the compiled chain from the outside in,
  against the clauses in reverse order. `certifiesClause` checks each clause
  as `FairInput.certifies` checks its one clause: the kind, `checkDefinition`
  against `Aᵢ`, and `checkObservation` against `eᵢ`. The innermost left
  operand must pass `SpecInput.certifies`. The clause count, order, kinds,
  actions and subscripts are all part of the certificate.
  `lowerFairClausesCertified` and `Quint.lowerFairClausesCertified` run the
  unchanged `lowerFormula` and then the check.
- The reference meaning is `fairClausesSpec`: `safety`, conjoined to the left
  with `fairClause` for each `FairMeaning` (kind, action meaning, subscript
  meanings). Each clause tests its own nonstuttering `ENABLED ⟨Aᵢ⟩_eᵢ`
  (`fairEnabled`).

| Theorem | Statement |
|---|---|
| `FairClausesInput.certifies_toFormula` | An accepted form is `fairClausesSpec` of the input's reference meanings, in every interpretation. |
| `CertifiedFairClauses.toFormula_eq` | A certified compiled formula is `denoteFairClauses` of its registry and definition. |
| `fairClausesSpec_sat_iff` | Satisfaction is the safety part and, **for every clause**, `fairPremise kindᵢ (fairEnabled Aᵢ eᵢ)` implying recurrent `fairStep Aᵢ eᵢ`. `fairClausesConj_sat_iff` is the underlying statement for any base. |
| `CertifiedFairClauses.sat_iff`, `CertifiedFairClauses.sat_stutterInvariant` | The two above, composed. Stuttering invariance. |
| `fairClausesSpec_singleton` | One clause: the reference formula is `fairSpec` (`rfl`). |
| `FairClausesInput.certifies_ofFair`, `parts_ofFair`, `ofRegistry_ofFair`, `CertifiedFair.toFairClauses` | One clause: the check is `FairInput.certifies`, and a definition that `FairInput.ofRegistry` reads is read as its one-clause list. |
| `lowerFairClausesCertified_fst` | The compiled result is unchanged. |

### What is checked

`tests/semantics/tla-quint/ServiceCycle.lean` (`make tla-import-check`).

**Provenance.** The two-clause source is an **authored regression, not Quint
output**. The pinned `ServiceCycle.tla` bytes are left as they are, and the
test appends one definition (unit 10), typed the way the exporter types its
temporal definitions:

```
both == safe /\ WF_phase(step) /\ SF_phase(service)
```

- **Compiled.** The parser reads `both` as
  `(safe /\ WF_phase(step)) /\ SF_phase(service)`; a `#guard` compares the
  whole parsed module with `tree` plus that unit. Certificates are issued
  for two clauses, three clauses, and explicit left parentheses. None is
  issued for:
  - right nesting, a bulleted list, `Safe` not leftmost, and `atStart` as `Safe`;
  - an inline first action, a state conjunct between the clauses, and a
    disjunction as the last conjunct;
  - `safe` alone.

  Through the new API the pinned `weak` and `strong` get certificates. The
  one-clause API still certifies them and still rejects `both`.
- **Kernel, binding.** `both_certified` decides `certifies`. `both_parts`
  reads `Safe` = unit 6, then the actions `step` (unit 4) and `service`
  (unit 2) in source order, with kinds `WF` and `SF` and one subscript
  component each. `both_body` shows that the selected body is the
  left-grouped tree.
- **Kernel, meaning.**
  - `both_formula`: the compiled formula is `fairClausesSpec` with clause
    meanings `[⟨WF, step, phase⟩, ⟨SF, service, phase⟩]`, from the general
    theorem.
  - `both_map_iff`: with injective numerals, on `τ.map encode` the formula
    holds exactly when `τ ⊨ Init /\ [][Next]_id`, `StepFair τ` and
    `ServeFair τ` all hold. This goes through `fairClausesConj_sat_iff` and
    the per-clause `step_clause_iff` and `serve_clause_iff`. Enabledness ranges
    over every successor valuation.
  - `both_each_clause`: each clause rejects a behavior the other accepts.
    `WF_phase(step)` rejects staying at `start`, and `SF_phase(service)` holds
    there because `service` is never enabled. `SF_phase(service)` rejects the
    bypass cycle, and `WF_phase(step)` holds there because `step` keeps
    moving. Both behaviors are safe, `both` rejects both of them, and it accepts
    the service cycle.
  - `strong_accepts_start`: the pinned one-clause `strong` accepts staying at
    `start`, while `both` rejects it.
- **Controls (kernel `decide`).**
  - These are rejected: omitting either clause, duplicating one, reversing the
    order, an empty list, swapped kinds, and swapped actions.
  - Swapped subscripts. In the authored variant
    `SF_<<phase, phase>>(service)`, the clauses have 1 and 2 components.
    Exchanging them is rejected, and that certificate and `both`'s do not cross.
  - A retargeted inner action, a flipped inner kind, and a changed `Safe` are
    each rejected.
  - Singleton. The one-clause `weak`, read through the new API, has the same
    compiled form, `Safe` and safety input as the `Fairness` certificate
    (`weak_clauses_ofFair`). `ofFair weakInput` certifies it.
  - Mutations. Each of these made the build fail, in the general proofs:
    dropping the per-clause kind check, and dropping the per-clause
    subscript check.
- **Audit.** The file's transitive axiom audit now also covers these theorems
  and the new library theorems.

### Outside the theorem

As for the one-clause certificate:

- the parser is `partial`;
- the resolver's tables and `FairClausesInput.ofRegistry` run in compiled code;
- the compiled lowering is validated output by output;
- the Quint exporter is unverified, and the two-clause source above is not
  claimed to be its output.

No general lowering of temporal formulas is certified. The admitted shape is
the left-nested chain above.
