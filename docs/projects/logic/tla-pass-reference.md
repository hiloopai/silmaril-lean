# Pass to reference: certified action lowering

Import `Silmaril.Logic.Temporal.TLA.PassReference.Thms`. This is the third
slice of row 14 of the [semantic coverage ledger](tla-semantic-coverage.md#dependency-ordered-backlog),
after [alpha-renaming](tla-alpha-renaming.md). It narrows the gap between the compiled
action lowering and the proven models. A total, kernel-visible certificate
check binds the compiled lowering's output to the resolved input it came from.
A general theorem says that every certified output denotes the reference
meaning of that input.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference.lean) ·
[Clients and controls](../../../Silmaril/Logic/Temporal/TLA/PassReference/Examples.lean) ·
[SANY oracle](../../../scripts/tla-pass-reference/check.py)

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
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/Spec.lean) ·
[Client and controls](../../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Examples.lean)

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
  - Definitions from other modules, and definitions with parameters (direct
    calls of first-order definitions in `Init` and `Next` bodies are admitted
    by [`SpecApply`](#safety-specifications-with-calls)).
  - Data-level calls of definitions inside an `=`.
  - Everything outside the action fragment.

  These get no certificate, and their compiled lowering is unchanged.
- No claim is made about the TLA+ language in general, and no verified
  compiler is claimed. This slice does not touch SQLite, Bags or the plain-BY
  and profiled proof scopes.

## Quint safety exports

Import `Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs`. This connects
the safety certificate to an exact pinned Quint export, rather than a
hand-written module. [Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/Quint/Defs.lean) ·
[Regression](../../../tests/semantics/tla-quint/ServiceCycle.lean) ·
[Quint import](tla-quint-import.md#a-certified-compiled-safe)

### The limiting constructs, and the addition

The easiest pinned export is
[ServiceCycle.tla](../../../tests/semantics/tla-quint/ServiceCycle.tla) (SHA-256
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
  [`Spec/Quote.lean`](../../../Silmaril/Logic/Temporal/TLA/PassReference/Spec/Quote.lean).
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
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/Fairness/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/Fairness/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/Fairness.lean) ·
[Regression](../../../tests/semantics/tla-quint/ServiceCycle.lean)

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
  quoter is [`Fairness/Quote.lean`](../../../Silmaril/Logic/Temporal/TLA/PassReference/Fairness/Quote.lean),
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

Still open in row 14: operator parameters beyond the unary fairness calls of
[Fairness of action calls](#fairness-of-action-calls), LET around hidden
binders, named subscripts, fairness of inline actions in certified
specifications, and fairness under INSTANCE replay. Several fairness conjuncts
are covered by the next section.

## Finite fairness conjunctions

Import `Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms`. This
extends the one-clause certificate to a finite conjunction of fairness
clauses over a certified safety definition. The `Fairness` API above is
unchanged, and every one-clause certificate is also a `FairClauses` certificate
(`CertifiedFair.toFairClauses`).
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/FairClauses/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/FairClauses/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/FairClauses.lean) ·
[Regression](../../../tests/semantics/tla-quint/ServiceCycle.lean)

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

Both are admitted, each with its own reader and check (the bulleted list is
described in [Bulleted lists](#bulleted-lists) below). The infix chain extends
the grouping of the one-clause `Fairness` shape clause by clause:

```
Fair == Safe /\ F₁ /\ … /\ Fₙ        (n ≥ 1; each Fᵢ is WF_eᵢ(Aᵢ) or SF_eᵢ(Aᵢ))
```

- every `/\` resolves to the built-in conjunction;
- `Safe` is the leftmost conjunct. It is a name for a same-module definition
  that the unchanged safety certificate admits;
- each `Aᵢ` is a name for a module definition, and each `eᵢ` is a subscript
  of the fragment, as in the one-clause shape.

These lower as before and get no infix certificate:

- a bulleted `/\` list (it has its own certificate below);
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

No general lowering of temporal formulas is certified. The admitted shapes
are the left-nested chain above and the bulleted list below.

### Bulleted lists

The idiomatic TLA+ layout of the same conjunction is a bulleted list:

```
Fair ==
  /\ Safe
  /\ F₁
  …
  /\ Fₙ                              (n ≥ 1; each Fᵢ is WF_eᵢ(Aᵢ) or SF_eᵢ(Aᵢ))
```

The parser reads it as one `Expr.junction .conjunction [Safe, F₁, …, Fₙ]`,
item `i` at `.operand i` of the body. `lowerFormula` lowers it to
`Form.junction .conjunction` with one compiled item per source item, in order.
Its meaning (`Form.junctionFormulaIn`) is the right-nested
`Safe ∧ (F₁ ∧ (… ∧ (Fₙ ∧ TRUE)))`. That is not the infix chain's term, so the
certificate proves agreement in semantics, not syntactic equality.

- The list's kind is conjunction. Its first item is the name `Safe`, read
  as the infix chain reads it, and the safety check is unchanged. Each later
  item is a clause of a named action, read by `FairClausesInput.clauseAt` at
  its own item site. There is at least one clause.
- `FairClausesInput.bulletParts` and `ofRegistryBullets` read it into the same
  `FairClausesInput` as the infix chain: `Safe`, its safety input, and the
  clauses in source order with their subscript sites in the list.
- `FairClausesInput.certifiesBullets` admits only
  `.junction .conjunction (safe :: items)`. `safe` must pass the unchanged
  `SpecInput.certifies`, and `certifiesItems` pairs the items with the clauses
  one to one, in order, using the infix `certifiesClause`. A missing or extra
  item fails, as does a non-clause item. `CertifiedFairBullets`,
  `certifyFairBullets`, `lowerFairBulletsCertified` and
  `Quint.lowerFairBulletsCertified` follow the infix API.
- The reference meaning is `fairBulletsSpec`: `safety` conjoined with the
  clauses to the right, ending in `TRUE`, as the list compiles.

These get no bulleted certificate: an infix chain, `Safe` not first, a
non-safety first item, a nested list or infix conjunction as an item, a state
item, a repeated `Safe`, a disjunction list or item, an inline action, `/\ Safe`
alone, and fairness under INSTANCE replay. The infix API keeps rejecting every
bulleted list.

| Theorem | Statement |
|---|---|
| `FairClausesInput.certifiesBullets_toFormula`, `CertifiedFairBullets.toFormula_eq` | An accepted list is exactly `fairBulletsSpec` of the input's reference meanings, trailing `TRUE` included, and `denoteFairBullets` of its registry and definition. |
| `fairBulletsConj_sat_iff` | A bulleted conjunction holds exactly when its base and every clause hold. |
| `fairBulletsConj_sat_iff_fairClausesConj`, `fairBulletsSpec_sat_iff_fairClausesSpec` | The bulleted conjunction and the infix chain of the same parts hold on the same behaviors. |
| `CertifiedFairBullets.sat_iff` | The same safety-and-every-clause statement as `CertifiedFairClauses.sat_iff`. |
| `CertifiedFairBullets.sat_iff_clauses` | A certified list and a certified infix chain whose inputs have the same reference parts hold on the same behaviors. |
| `CertifiedFairBullets.sat_stutterInvariant`, `lowerFairBulletsCertified_fst` | Stuttering invariance. The compiled result is unchanged. |

**Regression.** `ServiceCycleFairBullets` in
`tests/semantics/tla-quint/ServiceCycle.lean` appends to the pinned bytes an
**authored** unit 10, which is not Quint output (Quint did not produce these bullets):

```
both ==
  /\ safe
  /\ WF_phase(step)
  /\ SF_phase(service)
```

- **Compiled.** A `#guard` compares the whole parsed module with `tree` plus the
  one-list unit. Certificates are issued for one, two and three clauses and for
  the reversed clause order. None is issued for:
  - the infix chain (the infix API still certifies it, and still rejects the
    list);
  - `/\ safe` alone, or the pinned `safe`, `weak` and `strong`;
  - `safe` second or last, or `atStart` first;
  - a nested list, or `safe /\ WF…` or `WF… /\ SF…` as one item;
  - an inline action, a state item, a repeated `safe`, or a disjunction item.
- **Kernel, binding.** `bullets_certified` decides `certifiesBullets`.
  `bullets_parts` reads `Safe` = unit 6, then `step` (unit 4) with `WF` and
  `service` (unit 2) with `SF`, in source order. The subscript sites are
  `.operand 1` and `.operand 2` of the list, so their provenance is the bullet
  items. It also shows that the infix reader rejects the list body and the
  bulleted reader rejects the infix body. `bullets_body` shows that the
  selected body is one conjunction list, with the safety parts of the infix
  `both`.
- **Kernel, meaning.**
  - `bullets_formula`: the list is `fairBulletsSpec` of the infix `both`'s
    meanings.
  - `bullets_formula_ne`: as Core formulas, it is not the infix `both`.
  - `bullets_sat_iff_both`: the two hold on exactly the same behaviors.
  - `bullets_map_iff`: on encoded behaviors, the safety part, `StepFair` and
    `ServeFair`, derived through `fairBulletsConj_sat_iff`.
  - `bullets_each_clause`: staying at `start` fails only `WF_phase(step)`, and
    the bypass cycle fails only `SF_phase(service)`. The list rejects both
    and accepts the service cycle.
- **Controls (kernel `decide`).**
  - Clause lists: a missing, extra, duplicated or reversed clause and an empty
    list are rejected. So are swapped kinds, a retargeted action, a changed
    `Safe`, and the infix clauses' subscript sites.
  - Order: the reordered list certifies against its own clauses, and the two
    lists do not cross.
  - Compiled lists: `Safe` moved last, a missing item, an extra item, the
    clauses nested in an inner list, a disjunction list and the infix form are
    rejected. The infix check rejects the list.
  - The infix input's clauses would check the list's items, because the check
    reads the form against the input. That input is never selected for a list,
    since `bulletParts` rejects the infix body.
  - Mutations. Each of these made the build of the general proofs fail:
    accepting unmatched items, dropping the per-clause check, dropping the
    safety check, and accepting a disjunction list.
- **Audit.** The transitive axiom audit covers these theorems and the new
  library theorems.

The parser, the resolver, `ofRegistryBullets` (compiled code), the compiled
lowering and the Quint exporter stay outside the theorem, as above.

## Fairness of action calls

Import `Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Thms`. This extends
the fairness-clause certificates to clauses whose action is a call `A(t)` of a
unary definition. The `Spec`, `Fairness` and `FairClauses` APIs are unchanged.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/FairCall/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/FairCall/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/FairCall.lean) ·
[Regression](../../../tests/semantics/tla-quint/ServiceCycle.lean)

### Audit: before this slice

`WF_e(A(t))` was outside every certificate. `lowerFormula` lowers it, but not
the way it lowers `WF_e(A)`:

- A name `A` is expanded at its declaration (`aliasBody`) and split into
  predicate nodes.
- A call `A(t)` has an argument, so `aliasBody` does not apply. The whole call
  becomes one `Predicate.data` term. `DataElab` lowers the actual at the call's
  `.argument 0` site, in the caller's scope. It then lowers the callee's body at
  its home, with the parameter `home.child (.parameter 0)` bound to that term
  (`applyClosure`).

`FairInput.parts`, `FairClausesInput.chain` and `FairClausesInput.clauseAt`
read only a fairness action that is a name with no arguments, so a call got no
certificate. The regression checks that the `FairClauses` infix and bulleted
APIs still reject every call.

### The admitted fragment

The certificate covers the infix chain `Safe /\ F₁ /\ … /\ Fₙ` and the
bulleted list `/\ Safe /\ F₁ … /\ Fₙ`, with `n ≥ 1`. The one-clause
`Safe /\ WF_e(A(t))` is the chain with `n = 1`. Each `Fᵢ` is a `WF` or `SF`
clause of one of these actions:

- a named action, checked exactly as before (`SpecInput.checkDefinition`);
- a call `A(t)` that meets all of these:
  - `A` is a definition of the selected module, and the resolver's binding
    gives it exactly one expression slot (exact arity);
  - the call has exactly one argument;
  - `A`'s body lies in the action fragment of `Input.lower`, so it calls no
    other definition. This rules out recursion;
  - the actual `t` is a name or a natural-number literal (`Shape.isActual`).
    With no binder in scope, a name is a variable, a constant, `TRUE` or
    `FALSE`.

These lower as before and get no certificate:

- a binary callee;
- a callee that calls another definition;
- a primed or compound actual;
- `Safe` that is not leftmost or not a certified safety definition;
- every shape the `FairClauses` certificates reject.

A call with the wrong arity does not resolve.

### Definitions and theorems

- **Inputs.** `FairAction` is `named id` or `call callee argument actual`.
  `FairCallsInput` holds:
  - the selected definition and `Safe`;
  - the clauses (`FairActionClause`);
  - the module's unary definitions (`callees`), each read by `calleeOf`, which
    checks the slots `[.expression]`.
- **Readers.** `chain`/`parts` read the infix chain and `bulletParts` reads the
  bulleted list. Both read each clause with the shared `clauseAt`, which uses
  `actionAt`.
- **One clause checker.** `certifiesClause` checks the kind, the action
  (`checkAction`) and the subscript. The infix walk (`certifiesRev`) and the
  bulleted walk (`certifiesItems`) both use it.
- **The checked call.** For a call, `checkAction` requires one data term that
  is structurally equal to `lowerCall`. `lowerCall` restates the compiled
  call:
  - it lowers the actual with `Input.lower` at its argument site, with no
    binder in scope;
  - it then lowers the callee's body at its home, with the binder environment
    `[(callParameter home, actual term)]`.

  A body name denotes the actual only if the resolver resolved it to the
  parameter's declaration identity.
- **Meaning.** `denoteCall` denotes the actual at the call site.
  `denoteCallWith` then denotes the callee's body with the parameter bound to
  that meaning. Clause meanings are `FairMeaning`s, so the reference formulas
  are the existing `fairClausesSpec` and `fairBulletsSpec`. Each clause tests
  its own nonstuttering `ENABLED ⟨A(t)⟩_e`.
- **Entry points.** `lowerFairCallsCertified` and
  `lowerFairCallBulletsCertified` run the unchanged `lowerFormula` and then
  the check. `Quint.lowerFairCallsCertified` and
  `Quint.lowerFairCallBulletsCertified` are their Quint counterparts.

| Theorem | Statement |
|---|---|
| `FairCallsInput.lowerCall_denote`, `checkAction_denote` | A checked action, named or called, evaluates to its reference meaning in every interpretation. For a call: the actual's term evaluates to the actual's meaning, so the one-entry environments `Agrees`, and `Input.lower_denote` applies to the body. |
| `FairCallsInput.denoteCall_eq_some`, `denoteCall_congr` | Capture-free instantiation. The call's meaning is `denoteCallWith`, which reads only the callee, applied to the actual's meaning. The actual is denoted at its call site with no binder in scope, so no binder of the body can capture it. Two calls of the same callee whose actuals mean the same mean the same. |
| `denote_actual_state`, `FairCallsInput.denoteCall_state` | An admitted actual is a state function. The parameter reads its current value, and the parameter's prime reads its next value. |
| `FairCallsInput.denoteCall_fairEnabled` | The clause's enabledness test is some successor that is a step of the callee instantiated at that state function and changes the subscript. |
| `FairCallsInput.certifies_toFormula`, `CertifiedFairCalls.toFormula_eq`, `certifiesBullets_toFormula`, `CertifiedFairCallBullets.toFormula_eq` | A certified chain or list is `fairClausesSpec` or `fairBulletsSpec` of the input's reference meanings. |
| `CertifiedFairCalls.sat_iff`, `CertifiedFairCallBullets.sat_iff` | The formula holds exactly when the safety part holds and every clause holds, each on its own nonstuttering enabledness. |
| `…sat_stutterInvariant`, `lowerFairCallsCertified_fst`, `lowerFairCallBulletsCertified_fst` | Stuttering invariance. The compiled result is unchanged. |

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.

### What is checked

`ServiceCycleFairCall` in `tests/semantics/tla-quint/ServiceCycle.lean`
(`make tla-import-check`).

**Provenance.** This is an **authored regression, not Quint output**. The
pinned `ServiceCycle.tla` bytes are left as they are. The test appends two
units after the pinned `strong`, typed the way the exporter types
definitions:

```
serveAt(p) == phase = p /\ phase' := 3          \* unit 10
both == safe /\ WF_phase(serveAt(1))           \* unit 11
```

The source and its variants were not run through SANY or Apalache. Only the
repository's parser and resolver checked them.

- **Compiled.**
  - A `#guard` compares the parsed module with `tree` plus the two units.
  - Certificates are issued for:
    - the actuals `1`, `2` and `phase`;
    - `SF`;
    - the mixed chain `safe /\ WF_phase(step) /\ SF_phase(serveAt(2))`;
    - `WF_<<phase, phase>>(serveAt(1))`;
    - the bulleted `/\ safe /\ WF_phase(serveAt(1)) /\ SF_phase(service)`.
  - The infix and bulleted APIs do not cross.
  - The `FairClauses` APIs reject the calls.
  - The new APIs also certify the unchanged fixtures: the pinned `weak` and
    `strong`, and the infix and bulleted `both` of named actions.
- **Kernel, binding.**
  - `one_certified`, `two_certified`, `phase_certified` and `mixed_certified`
    decide the checks.
  - `call_parts` reads from the quoted body:
    - `Safe` = unit 6;
    - the call of `serveAt` (unit 10), with its actual at `.argument 0`;
    - the actual `1`, `2` or the name `phase`, which resolves to the variable;
    - the one recorded callee.

    It also shows that the named-action readers reject the call body.
  - `callee_tree` shows the recorded callee body, and that its `p` resolves to
    `callParameter`.
- **Kernel, meaning.**
  - `call_meanings`: each call is `serveAt`'s body with the actual's meaning
    bound to the parameter. `phase_call_state` applies `denoteCall_state`.
  - `one_formula`, `two_formula`, `phase_formula` and `mixed_formula` come
    from the general theorems.
  - `one_eq_weak`: `serveAt(1)` gives the same Core formula as the pinned
    `weak` of `service`. The two compiled forms differ and do not cross.
  - `actual_changes_fairness`: both behaviors below are safe.
    - Staying `ready` violates `WF_phase(serveAt(1))` and satisfies
      `WF_phase(serveAt(2))`.
    - Staying `bypass` does the opposite.
  - `phase_nonstuttering`: `serveAt(phase)` is `phase = phase /\ phase' := 3`.
    - At `served`, its raw `ENABLED` holds, but `ENABLED ⟨serveAt(phase)⟩_phase`
      does not.
    - The certified formula accepts staying `served`, and the same clause with
      the raw test rejects that behavior.
    - Staying `ready` is rejected.
- **Controls (kernel `decide`).**
  - Actual. The `1`, `2` and `phase` certificates do not cross. Recording `1`
    as `2`, or as a name, is rejected.
  - Named versus call. The named `service` and `serveAt(1)` certificates do not
    cross, and the named action does not check the call's term: their primes
    have different sites.
  - Retargeting. Each of these is rejected:
    - the callee read as `service` (nullary, not recorded);
    - the callee recorded at another home;
    - the parameter's use retargeted to `phase` or to a second parameter;
    - the state actual moved off its site.
  - Arity. `actionAt` reads only one-argument calls with a name or literal
    actual, and the check rejects any other actual shape. A compiled binary
    callee gets no certificate.
  - Kind and subscript. A flipped kind and an emptied subscript are rejected.
    The `<<phase, phase>>` and `phase` certificates do not cross.
  - Recursion. A callee whose body calls `service` gets no certificate.
- **Mutations.** Each of these made the build fail:
  - in the library proofs:
    - reading the reference parameter at the next state;
    - dropping the actual guard from `lowerCall` only;
    - dropping the per-clause kind check;
    - accepting any data term for a call;
  - in the regression:
    - stating actual `2` for `serveAt(1)`;
    - reading the parameter at the next state in the stated meaning;
    - changing the callee's guard;
    - flipping the arity control.

### Outside the theorem

- The parser is `partial`. A compiled `#guard` checks the parsed tree, and
  no parser proof is claimed.
- The resolver, `calleeOf` and `FairCallsInput.ofRegistry` run in compiled
  code. The kernel re-reads the clause's action from the quoted body, but the
  callee bodies and the resolver's reference table are compiled outputs.
- The compiled lowering is validated output by output, not proved.
- The Quint exporter is unverified, and the source above is authored. It is
  not claimed to be exporter output.
- **Not admitted.**
  - Callees with several parameters (covered by
    [the n-ary certificate](#fairness-of-calls-with-several-arguments)), or
    with operator parameters.
  - Callees from other modules or through INSTANCE, and callees that call other
    definitions.
  - Actuals beyond a name or a literal: primed, compound or LET-bound
    (state-level compound and LET actuals are covered by the n-ary
    certificate).
  - Calls of definitions inside `Init`, `Next` or another predicate, and calls
    inside the safety part.
  - Fairness under INSTANCE replay.

## Fairness of calls with several arguments

Import `Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms`. This
generalizes the unary call certificate to a call `A(t₁, …, tₙ)` of a
first-order definition with `n ≥ 1` expression parameters, with state-level
actuals. The `FairCall` API, its tests and the pinned Quint bytes are
unchanged; a theorem shows that every unary certificate is also a certificate
of the new path with the same reference formula.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/FairApply/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/FairApply/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/FairApply.lean) ·
[Unary agreement proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/FairApply/Unary.lean) ·
[Regression](../../../tests/semantics/tla-quint/ServiceCycleApply.lean)

### The compiled call

`lowerFormula` lowers `A(t₁, …, tₙ)` as one data term. `lowerApplication`
first requires as many arguments as the binding has slots. `DataElab` then
lowers each actual at `.argument j` in the caller's scope. Finally
`applyClosure` lowers the callee body with all the formals
`home.child (.parameter j)` bound at once, the `j`-th to the `j`-th actual's
term.

### The admitted fragment

The infix chain and the bulleted list, as for unary calls. Each clause's
action is a named action, checked as before, or a call that meets all of
these:

- `A` is a definition of the selected module. Its binding has `n ≥ 1` slots,
  all expression slots (`calleeOf`), so there are no operator parameters and
  no higher-order calls.
- The call has exactly `n` arguments, each an expression. `lowerCall`
  compares the count with the recorded arity.
- `A`'s body lies in the action fragment of `Input.lower`, so it calls no
  other definition and cannot recurse.
- Each actual is a **state-level** shape of the fragment (`Shape.isState`): a
  name, a literal, `\lnot`, `=`, `/=`, `:=`, the Boolean connectives and
  nullary `LET`, with no prime anywhere. It is lowered and denoted at its own
  site with no binder in scope.

These lower as before and get no certificate: a primed actual (in any
position), a callee with an operator parameter (called with a `LAMBDA`), a
callee that calls another definition, and `Safe` that is not leftmost. A
call with the wrong number of arguments does not resolve. The resolver also
rejects a parameter named like a variable, and a `LET` in the callee body that
rebinds a parameter.

### Definitions and theorems

- **Inputs.** `FairApplyAction` is `named id` or `call callee arguments`,
  with each actual's site and shape. `FairApplyInput.callees` records each
  first-order definition with its home, arity and parsed body.
- **The argument vector.** `bindParameters home 0 values` binds the `j`-th
  value to `parameterId home j`. `Input.lowerArguments` and
  `Input.denoteArguments` lower and denote each actual at its site with no
  binder.
- **The checked call.** `lowerCall` checks that every actual is state-level and
  that the count matches the arity, lowers the actuals, then lowers the callee
  body with `bindParameters` as `Input.lower`'s binder environment. This is
  the existing binder-environment lowering of LET binders, used once for all
  parameters; no per-arity code. `denoteCall` and `denoteCallWith` are the
  meaning counterparts, through `Input.denote`.
- **One clause checker.** `certifiesClause`, shared by `certifiesRev` (infix)
  and `certifiesItems` (bulleted).
- **Entry points.** `lowerFairApplyCertified`,
  `lowerFairApplyBulletsCertified`, and their `Quint.*` counterparts.

| Theorem | Statement |
|---|---|
| `bindParameters_lookup`, `bindParameters_lookup_other`, `parameterId_inj` | Simultaneous substitution: in the call environment parameter `j` reads the `j`-th actual, and no other declaration is bound. |
| `Input.denoteArguments_eq_some` | The actuals' meanings: one per actual, each denoted at its own site with no binder in scope. |
| `FairApplyInput.lowerCall_denote`, `checkAction_denote` | A checked call evaluates to its reference meaning in every interpretation. Each actual's term evaluates to its meaning, so the call environments `Agrees`, and `Input.lower_denote` applies to the body. |
| `FairApplyInput.denoteCall_eq_some`, `denoteCallWith_eq_some`, `denoteCall_congr` | Capture-free instantiation. The call means the callee body denoted once, with every parameter bound to its actual's call-site meaning. Calls whose actuals mean the same mean the same. |
| `Input.denote_state`, `FairApplyInput.denoteCall_state`, `denoteCall_fairEnabled` | State-level shapes denote state functions, so each parameter reads its actual's current value and its prime the next value; the clause's nonstuttering enabledness on that instance. |
| `FairApplyInput.certifies_toFormula`, `CertifiedFairApply.toFormula_eq`, `sat_iff`, and the bulleted counterparts | A certified chain or list is `fairClausesSpec` or `fairBulletsSpec` of the reference meanings. |
| `FairApplyInput.ofRegistry_of_unary`, `FairCallsInput.AgreesApply.certifies`, `.denoteCall`, `.denoteParts`, `CertifiedFairCalls.toApply`, `CertifiedFairCalls.denoteFairApply_eq`, and the bulleted counterparts | The unary API agrees with the new path: every input the unary reader accepts is read here as an agreeing input (the unary call as the one-argument call, its callee at arity one), the unary check implies this check of the same compiled form, and the reference formulas are equal. |

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.

### What is checked

`ServiceCycleApply` in `tests/semantics/tla-quint/ServiceCycleApply.lean`
(`make tla-import-check`).

**Provenance.** This is an **authored regression, not Quint output**. The
pinned `ServiceCycle.tla` bytes are left as they are. The test appends two
units after the pinned `strong`:

```
move(p, q) == phase = p /\ phase' := q        \* unit 10
both == safe /\ WF_phase(move(1, 3))          \* unit 11
```

The source and its variants were checked only by the repository's parser and
resolver, not by SANY or Apalache.

- **Compiled.** A `#guard` compares the parsed appended units with the
  authored trees. Certificates are issued for `move(1, 3)`, `move(3, 1)`,
  `move(LET q == 1 IN q, 3)`, `move(LET q == 3 IN q, LET p == 1 IN p)`, the
  state actuals `phase` and `1 = 1`, `SF`, a mixed chain and the bulleted
  list. The unary API rejects the binary call; the new API certifies a unary
  call. Controls: one or three arguments do not resolve; primed actuals, a
  callee calling `service` and an operator parameter get no certificate; a
  parameter named `phase` and a body `LET` that rebinds `p` do not resolve.
- **Kernel, binding.** `call_parts` reads the callee (unit 10, arity 2) and
  both actuals with their sites from the quoted body. `callee_tree` shows `p`
  and `q` in the body resolve to parameters 0 and 1, while the caller's `q` in
  `LET q == 1 IN q` resolves to the caller's `LET` binder.
- **Kernel, meaning.** `call_meanings` (both orders, the shadowing actual and
  the state actual, by `rfl`), `shadow_vector` (the actuals mean `[1, 3]`, and
  `bindParameters_lookup` binds each to its parameter), `phase_call_state`,
  and the formulas from the general theorems. `shadow_eq_oneThree`: the
  shadowing call's certified formula is that of `move(1, 3)`.
  `swap_changes_fairness`: both behaviors are safe; staying `ready` violates
  `WF_phase(move(1, 3))` and satisfies `WF_phase(move(3, 1))`, and staying
  `served` does the opposite.
- **Controls (kernel `decide`).** The `move(1, 3)`/`move(3, 1)` certificates
  do not cross, and recording the actuals in the other order is rejected. A
  literal lowers to the same term at any site, so the site control uses the
  state actual: `phase` recorded at `.argument 1` is rejected. Also rejected:
  a dropped or added actual, a recorded arity of 1 or 3, the callee read as
  `service`, recorded at another unit or in another module, a parameter use
  retargeted to the other parameter, to `phase` or to a third parameter, a
  primed actual or an operator argument at the reader, a primed actual at the
  check, a flipped kind, an emptied subscript, and crossing between the infix
  and bulleted layouts.
- **Mutations.** Each of these made the build or the regression fail:
  dropping the arity comparison from `lowerCall`; binding the parameters in
  reverse order in both the lowering and the meaning.

### Outside the theorem

- The parser, the resolver, `calleeOf`, `FairApplyInput.ofRegistry` and the
  compiled lowering run in compiled code and are validated output by output,
  not proved. The Quint exporter is unverified, and the source above is
  authored.
- **Not admitted.** Operator parameters and higher-order calls; recursive
  callees and callees that call other definitions; callees from other modules
  or through INSTANCE; primed actuals; calls inside fairness actions or other
  predicates (direct calls in `Init` and `Next` bodies are admitted by
  [`SpecApply`](#safety-specifications-with-calls)); fairness under INSTANCE
  replay.
- **Shared call scope.** `lowerCall`, `checkCall`, `denoteCall` and
  `denoteCallWith` are defined once on a `CallScope` (a caller's resolved
  input and the module's recorded callees); the `FairApplyInput` functions of
  the same names are that scope's, so `SpecApply` reuses the same checked
  application.

## Safety specifications with calls

Import `Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms`. This
extends the [safety certificate](#safety-specifications) to
`Spec == Init /\ [][Next]_sub` whose named `Init` and `Next` bodies (and the
nullary definitions they expand) apply first-order definitions directly, as
in `Next == move(0, 1) \/ move(3, 0)`. The calls use the checked application
of [`FairApply`](#fairness-of-calls-with-several-arguments) unchanged. The
`Spec` and fairness APIs and the pinned Quint bytes are unchanged; a theorem
shows that every `Spec` certificate is also a certificate of the new path with
the same reference formula.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/SpecApply/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/SpecApply/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/SpecApply.lean) ·
[Regression](../../../tests/semantics/tla-quint/ServiceCycleSpecApply.lean)

### The compiled body

`lowerFormula` expands the names `Init` and `Next` to their bodies, splits
`\lnot` and the binary Boolean connectives, and lowers any other node as one
data term. A call `A(t₁, …, tₙ)` is not expanded as a name: it is lowered as a
data term exactly as a fairness action's call is (arity check, actuals at
`.argument j`, then `applyClosure` with all formals bound at once).

### The admitted fragment

`CallBody.read` reads a definition body as Boolean structure over leaves:

- a subtree in the fragment of `Shape.ofSurface` is one leaf, checked and
  denoted as in `Spec` (`Input.checkPredicate`, `Input.denotePredicate`),
  including the expansion of names to nullary definitions;
- a prefix or infix node outside that fragment, whose operator is read from
  the resolver at its site: `\lnot` or a binary Boolean connective;
- a **direct call**, read by `FairApplyInput.actionAt`: the callee and the
  state-level actuals with their sites.

A call is checked by `CallScope.checkCall` and denoted by
`CallScope.denoteCall` in the scope of the body it occurs in
(`SpecApplyInput.scope`): same-module callees recorded by `moduleCallees`
(expression parameters only), exact arity, call-free callee bodies in the
action fragment, state-level actuals. Name expansion is bounded by the number
of nullary definitions, so the call structure is bounded and not recursive.

These lower as before and get no certificate: a primed actual, a callee with
an operator parameter, a callee that calls another definition, and a call
used as a data operand (`phase' = move(0, 1)`). A call with the wrong number
of arguments does not resolve.

### Definitions and theorems

- **Inputs.** `SpecApplyInput` is a `SpecInput` with the module's
  first-order definitions (`SpecApplyInput.ofSpec`, `ofRegistry`).
- **The check.** `checkBody` (leaf, call, `\lnot`, binary connective),
  `checkDefinition` (fuelled expansion), `certifies` (the form
  `.binary .and (.state p) (.alwaysBracket q obs)`), `CertifiedSpecApply`,
  `lowerSpecApplyCertified` and `Quint.lowerSpecApplyCertified`.
- **Meaning.** `denoteBody`, `denoteDefinition`, `denoteParts`, and the
  unchanged `safety` formula.

| Theorem | Statement |
|---|---|
| `CallScope.checkCall_denote`, `CallScope.denoteCall_eq_some`, `denoteCallWith_eq_some`, `denoteCall_state` | The checked call in any call scope; the `FairApplyInput` theorems are their instances. |
| `SpecApplyInput.checkBody_denote`, `checkDefinition_denote`, `denoteBody_call` | A checked body evaluates to its reference meaning in every interpretation; a direct call means `CallScope.denoteCall` in the body's scope. |
| `SpecApplyInput.certifies_toFormula`, `CertifiedSpecApply.toFormula_eq`, `sat_iff`, `sat_stutterInvariant`, `lowerSpecApplyCertified_fst` | A certified compiled form is `safety` of the reference meanings of `Init`, `Next` and the subscript; the entry point returns the compiled result unchanged. |
| `SpecApplyInput.certifies_of_spec`, `denoteParts_of_spec`, `CertifiedSpec.toApply`, `CertifiedSpec.denoteSpecApply_eq` | The `Spec` API agrees with the new path: a fragment body is one leaf, so the `Spec` check implies this check with the same meanings and reference formula. |

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.

### What is checked

`ServiceCycleSpecApply` in
`tests/semantics/tla-quint/ServiceCycleSpecApply.lean` (`make tla-import-check`).

**Provenance.** This is an **authored regression, not Quint output**. The
pinned `ServiceCycle.tla` bytes are left as they are. The test appends five
units after the pinned `strong`:

```
move(p, q) == phase = p /\ phase' := q        \* unit 10
at(p)      == phase = p                       \* unit 11
start      == at(0)                           \* unit 12
moves      == move(0, 1) \/ move(3, 0)        \* unit 13
spec       == start /\ [][moves]_phase        \* unit 14
```

The source and its variants were checked only by the repository's parser and
resolver, not by SANY or Apalache.

- **Compiled.** A `#guard` compares the parsed appended units with the
  authored trees. Certificates are issued for both orders of the actuals, the
  shadowing actual `LET q == 0 IN q`, the state actual `phase`, a Boolean
  actual, `\lnot` and `/\` over calls, a call next to a fragment leaf, an
  `Init` disjunction of calls, and a name expanding to a body with calls. The
  `Spec` API rejects the call body and still certifies the pinned `safe`,
  which the new API also certifies. Controls: one or three arguments do not
  resolve; primed actuals (either position), a callee calling `init`, an
  operator parameter and a call as a data operand get no certificate; a
  parameter named `phase` and a body `LET` that rebinds `p` do not resolve.
- **Kernel, binding.** `call_parts` reads `Init` as the call `at(0)` and
  `Next` as the disjunction of two `move` calls, each actual at its own
  `.argument j`. `callee_tree` shows the caller's `q` in `LET q == 0 IN q`
  resolves to the caller's `LET` binder, not `move`'s parameter.
- **Kernel, meaning.** `parts_meanings` (by `rfl`), the formulas from the
  general theorems, and `shadow_eq_x`: the shadowing body's certified formula
  is that of `move(0, 1) \/ move(3, 0)`. `swap_changes_safety`: `0, 1, 1, …`
  satisfies `start /\ [][move(0, 1) \/ move(3, 0)]_phase` and not the
  swapped `move(1, 0) \/ move(0, 3)`; `0, 3, 3, …` does the opposite.
- **Controls (kernel `decide`).** The two certificates do not cross; a body
  with swapped actuals or swapped branches, a dropped or added actual, a
  recorded arity of 1 or 3, the call retargeted to `service` or `at`, `move`
  recorded at another unit or in another module, a parameter use retargeted,
  a primed actual or operator argument at the reader, a primed actual at the
  check, and the disjunction retargeted to `\land` are each rejected.
- **Mutations.** Each of these made the build or the regression fail:
  checking a connective's right operand at the left operand's site;
  denoting a connective's operands in swapped order.

### Outside the theorem

- The parser, the resolver, `calleeOf`, `SpecInput.ofRegistry` and the
  compiled lowering run in compiled code and are validated output by output,
  not proved. The Quint exporter is unverified, and the source above is
  authored.
- **Not admitted.** Bulleted `\/` and `/\` lists in bodies; calls inside a
  callee; operator parameters and higher-order calls; callees from other
  modules or through INSTANCE; primed actuals. `Init` or `Next` written as a
  call in the specification itself (`[][Next(x)]_v`) is admitted by
  [`SpecCallInput`](#calls-as-the-specifications-operands).

## Calls as the specification's operands

Import `Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms`. This
extends [`SpecApply`](#safety-specifications-with-calls) to
`Spec == Start(t₁, …, tₙ) /\ [][Step(u₁, …, uₘ)]_sub`, where `Init` and
`Next` are themselves direct calls rather than names of bodies that call.
Each operand is a name or a call. Calls use the same `CallScope` application
(exact arity, same-module first-order callees with call-free bodies in the
action fragment, state-level actuals bound simultaneously), in the scope of
the selected definition. Named operands are checked and denoted as in
`SpecApply`, and the reference formula is the unchanged `safety`. The
`Spec`, `SpecApply` and fairness APIs and the pinned Quint bytes are
unchanged.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/SpecApply/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/SpecApply/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/SpecApply/Operands.lean) ·
[Fixture](../../../tests/semantics/tla-quint/CallSpec.tla) ·
[Regression](../../../tests/semantics/tla-quint/CallSpec.lean)

### The admitted shape

`SpecCallInput.parts` reads `Init /\ [][Next]_sub` with `/\` and `[]`
resolved to the built-in operators. Each operand is read by
`FairApplyInput.actionAt`: a name, or a call `A(t₁, …, tₙ)` with `n ≥ 1`
expression arguments, each state-level, at `.argument j` of the operand's
site, with no INSTANCE selector. The subscript is read as in `Spec`. The
compiled lowering emits `.binary .and (.state p) (.alwaysBracket q obs)`,
with an operand call lowered as one data term.

- **State-level `Init`.** A call as `Init` is admitted only when the callee's
  body is a state-level fragment shape (`CallScope.stateCallee`: no prime).
  The reference meaning of such an operand is defined under the same gate,
  and `SpecCallInput.denoteOperand_call_state` proves it a state function.
  The resolver's level check also rejects an action-level left conjunct
  before lowering. `Next` may be state- or action-level.
- **Not admitted.** Operands other than a name or a direct call (a
  disjunction of calls as `Next` is admitted only inside a named body, by
  `SpecApply`); primed actuals; operator parameters and higher-order calls;
  INSTANCE-qualified calls and callees from other modules. Outer `WF`/`SF`
  conjuncts over a call-operand safety part are admitted by
  [`SpecCallFairInput`](#one-specification-with-call-operands-and-fairness).

### Definitions and theorems

- **Inputs.** `SpecCallInput` (the selected definition, two `FairApplyAction`
  operands, the subscript, the module's nullary and first-order definitions),
  `SpecCallInput.ofRegistry`, `scope`, and `bodies` (the input as `SpecApply`
  reads named bodies). `SpecCallInput.ofApply` maps a `SpecApply` input to
  named operands.
- **The check.** `checkOperand` (a name by `SpecApplyInput.checkDefinition`,
  a call by `CallScope.checkCall`, gated by `stateCallee` for `Init`),
  `certifies`, `CertifiedSpecCall`, `lowerSpecCallCertified` and
  `Quint.lowerSpecCallCertified`.
- **Meaning.** `denoteOperand`, `denoteParts`, `denote`, `denoteSpecCall`,
  with the unchanged `safety`.

| Theorem | Statement |
|---|---|
| `SpecCallInput.checkOperand_denote`, `denoteOperand_call` | A checked operand evaluates to its reference meaning in every interpretation; an operand call means `CallScope.denoteCall` in the selected definition's scope. |
| `SpecCallInput.denoteOperand_call_state` | A call admitted as `Init` means a state function. |
| `SpecCallInput.certifies_toFormula`, `CertifiedSpecCall.toFormula_eq`, `sat_iff`, `sat_stutterInvariant`, `lowerSpecCallCertified_fst` | A certified compiled form is `safety` of the reference meanings; the entry point returns the compiled result unchanged. |
| `SpecCallInput.ofRegistry_of_apply`, `certifies_ofApply`, `denoteParts_ofApply`, `CertifiedSpecApply.toCall`, `CertifiedSpecApply.denoteSpecCall_eq` | Every input `SpecApply` reads is read here with named operands, with the same check and meanings; every `SpecApply` certificate is a certificate here with the same reference formula. |

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.

### What is checked

`CallSpec` in `tests/semantics/tla-quint/CallSpec.lean`
(`make tla-import-check`), over the **authored standalone fixture**
`CallSpec.tla` (not Quint output; checked only by the repository's parser and
resolver, not by SANY or Apalache):

```
Start(a, b) == x = a /\ y = b                          \* state-level
Step(u, v)  == x = u /\ x' := v /\ y' := y
Begin(a)    == x' := a /\ y' := 0                      \* action-level
spec        == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>
swapped     == Start(1, 0) /\ [][Step(1, 0)]_<<x, y>>
back        == Start(0, 0) /\ [][Step(1, 0)]_<<x, y>>
narrow      == Start(0, 0) /\ [][Step(0, 1)]_x
named       == init0 /\ [][next0]_<<x, y>>             \* init0 == Start(0, 0), next0 == Step(0, 1)
```

- **Source to output.** A `#guard` shows the parser reads the bytes as the
  authored trees; `source_trees` shows (by `rfl`) that the quoted inputs hold
  exactly those trees; `operand_parts` re-reads the operands from the quoted
  body in the kernel (`SpecCallInput.parts`) and decides each call's callee,
  actuals and sites; the kernel decides `certifies` for all five quoted forms.
- **Meaning.** `parts_meanings` (by `rfl`) and the formulas from the general
  theorem. `actuals_change_safety`: `x = 0, 1, 1, …` (with `y = 0`) satisfies
  `spec` and neither `swapped` nor `back` (only `Next`'s actuals swapped);
  `x = 1, 0, 0, …` satisfies `swapped` and not `spec`.
  `subscript_changes_safety`: a step changing only `y` is allowed by `narrow`
  and not by `spec`. `init_state` instantiates `denoteOperand_call_state`.
  `apply_api`: `named` read through `SpecApply` is certified here through
  `ofApply`, and `SpecApply` certificates map with the same formula.
- **Compiled controls.** Certified: literal, state, Boolean and `LET`
  actuals; either subscript; an action-level callee as `Next`; `named`. The
  `SpecApply` entry rejects call operands and certifies `named`. The level
  check rejects `Begin(0)`, `Step(0, 1)` or `Start(x', 0)` as `Init`; a primed
  `Next` actual in either position, swapped operands, a disjunction as `Next`,
  `\/` for `/\` and an operator-parameter callee get no certificate; a wrong
  arity does not resolve.
- **Kernel controls (`decide`).** The certificates of `spec`, `swapped`,
  `back` and `narrow` do not cross; swapped recorded actuals, a reversed or
  shortened subscript, a dropped or added actual, a recorded arity of 1 or 3,
  an operand retargeted to another callee, `Step` recorded at another unit or
  module, a primed actual (at the reader and at the check), an operator
  argument and an INSTANCE-qualified call are rejected. **Action-level `Init`,
  discriminated:** with `Step(0, 1)` and its compiled predicate as both
  operands, every part of the check passes except the `Init` state gate, and
  the form is rejected.
- **Mutations.** Dropping the `Init` state gate from `checkOperand` broke the
  proof and the discriminating control; checking `Next`'s predicate against
  the `Init` operand broke the proof.

### Outside the theorem

- The parser, the resolver, the level check, `calleeOf`,
  `SpecCallInput.ofRegistry` and the compiled lowering run in compiled code
  and are validated output by output. The kernel starts from the quoted
  resolved input (reference table and parsed trees): it does not re-run the
  parser or the resolver, so the step from bytes to trees is a compiled
  `#guard`, and the step from trees to reference table is trusted.
- Outer fairness: `SpecCallInput.certifies` and `certifies_toFormula` are
  stated on the safety form alone. [One specification with call operands and
  fairness](#one-specification-with-call-operands-and-fairness) reuses them as
  the safety part of a `WF`/`SF` conjunction.

## One specification with call operands and fairness

Import `Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Thms`. This
certifies one definition that states the whole specification, with call
operands and fairness clauses:

```
fair == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1))

fair ==
  /\ Start(0, 0)
  /\ [][Step(0, 1)]_<<x, y>>
  /\ WF_<<x, y>>(Step(0, 1))
```

In [`FairApply`](#fairness-of-calls-with-several-arguments), the safety part
is a name `Safe` for another definition. Here it is written inline, with
`Init` and `Next` each a name or a direct call, as in
[`SpecCallInput`](#calls-as-the-specifications-operands). The `Spec`,
`SpecApply`, `SpecCall` and fairness APIs and the pinned Quint bytes are
unchanged. `FairApply.Thms` gains two statements,
`FairApplyInput.certifiesClause_toFormula` and `certifiesItems_toFormula`.
They expose existing proofs.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/PassReference/SpecCallFair/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/PassReference/SpecCallFair/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference/SpecCallFair.lean) ·
[Fixture](../../../tests/semantics/tla-quint/CallSpecFair.tla) ·
[Regression](../../../tests/semantics/tla-quint/CallSpecFair.lean)

### The admitted shape

- **Infix.** `/\` is left-associative, so
  `Init /\ [][Next]_sub /\ F₁ /\ … /\ Fₖ` parses as
  `((Init /\ [][Next]_sub) /\ F₁) /\ … /\ Fₖ`, with `k ≥ 1`. Every `/\`
  resolves to the built-in conjunction. `SpecCallFairInput.chain` reads each
  clause with `FairApplyInput.clauseAt`. It reads the innermost conjunction with
  `SpecCallInput.partsAt`, the reader of `SpecCallInput.parts` at a site
  (`SpecCallInput.parts_eq_partsAt`).
- **Bulleted.** The list is one conjunction list `[Init, [][Next]_sub, F₁, …, Fₖ]`.
  Its first two items sit at `.operand 0` and `.operand 1` of the list. The
  infix reader reads `Init` and the box at these same sites, so both layouts
  read them with `SpecCallInput.operandsAt`. The clauses are items `2, 3, …`,
  read by `FairApplyInput.bulletClauses`.
- **Operands and clauses.** `Init`, `Next` and each fairness action are a
  name or a direct call `A(t₁, …, tₙ)`, read by `FairApplyInput.actionAt`.
  Calls are same-module, exact-arity and first-order, and their callee bodies
  are call-free fragment bodies, so they do not recurse. Their actuals are
  state-level and are bound all at once (`CallScope`). A call as `Init` needs a
  state-level callee (`CallScope.stateCallee`).
- **Not admitted.** These lower as before and get no certificate:
  - right nesting `Init /\ ([][Next]_sub /\ F)`;
  - no clause (that is the `SpecCall` certificate);
  - a state conjunct among the clauses, or a clause first;
  - `Init /\ [][Next]_sub` as one list item, or two clauses in one item;
  - an inline fairness action;
  - a named fairness action whose body calls (`FairApply` checks named
    actions with the `Spec` check);
  - a primed actual;
  - higher-order calls.

  Callees from other modules, INSTANCE and fairness under INSTANCE replay are
  not admitted either. The level check rejects an action-level `Init` before
  lowering, and a wrong arity does not resolve.

### Definitions and theorems

- **Inputs.** `SpecCallFairInput` is a `SpecCallInput` with clauses. The
  `SpecCallInput` is the selected definition, with the operands and the box
  subscript at their sites in it and the module's definitions.
  `SpecCallFairInput.ofRegistry` and `ofRegistryBullets` read it.
- **The clause context.** `SpecCallFairInput.fair` is the `FairApplyInput`
  whose `certifiesClause` and `denoteClauses` check and denote the clauses.
  Its call scope is the safety part's (`fair_calls`, by `rfl`). Its named
  actions read the safety part's module definitions (`fair_actions`). No
  `FairApplyInput` check of a `Safe` name is used.
- **The check.** `certifiesRev` is `FairApplyInput.certifiesRev` with the
  unchanged `SpecCallInput.certifies` at the base (`certifiesRev_nil`).
  `certifiesBullets` admits `.junction .conjunction (init :: box :: items)`.
  It passes `.binary .and init box` to `SpecCallInput.certifies` and `items`
  to `FairApplyInput.certifiesItems`. The entry points are
  `CertifiedSpecCallFair`, `lowerSpecCallFairCertified`, their bulleted
  counterparts and `Quint.lowerSpecCallFair{,Bullets}Certified`.
- **Meaning.** `denoteParts` is `SpecCallInput.denoteParts` followed by
  `FairApplyInput.denoteClauses`.
  - The infix reference formula is the unchanged `fairClausesSpec`.
  - The bulleted one is `callBulletsSpec`, the conjunction as the list
    compiles it: the state conjunct, then `fairBulletsConj` over the box,
    ending in `TRUE`.

| Theorem | Statement |
|---|---|
| `SpecCallFairInput.certifies_toFormula`, `CertifiedSpecCallFair.toFormula_eq` | A certified infix form is `fairClausesSpec` of the reference meanings in every interpretation. It is also `denoteSpecCallFair` of its registry and definition. |
| `CertifiedSpecCallFair.sat_iff`, `sat_safety` | Satisfaction is the safety part and, for each clause, its premise on its own nonstuttering `ENABLED ⟨Aᵢ⟩_eᵢ` forcing recurrent `⟨Aᵢ⟩_eᵢ` steps. A satisfying behavior satisfies the safety part. |
| `SpecCallFairInput.certifiesBullets_toFormula`, `CertifiedSpecCallFairBullets.toFormula_eq`, `sat_iff` | The same for the bulleted list, with `callBulletsSpec`. |
| `callBulletsSpec_sat_iff` | The two layouts of the same parts hold on the same behaviors. |
| `SpecCallInput.parts_eq_partsAt`, `SpecCallFairInput.fair_calls`, `fair_actions`, `certifiesRev_nil` | The delegated reader, call scope, named-action context and safety check are those of `SpecCall` and `FairApply`. |
| `sat_stutterInvariant`, `lowerSpecCallFair{,Bullets}Certified_fst` | Stuttering invariance. The compiled result is unchanged. |

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.

### What is checked

`CallSpecFair` in `tests/semantics/tla-quint/CallSpecFair.lean`
(`make tla-import-check`) runs on the **authored standalone fixture**
`CallSpecFair.tla`. It is not Quint output. Only the repository's parser and
resolver have read it; SANY and Apalache have not.

```
Start(a, b) == x = a /\ y = b                          \* unit 2, state-level
Step(u, v)  == x = u /\ x' := v /\ y' := y             \* unit 3
Begin(a)    == x' := a /\ y' := 0                      \* unit 4, action-level
Reset       == x = 1 /\ x' := 0 /\ y' := y             \* unit 5
cycle       == Step(0, 1) \/ Reset                     \* unit 6
fair    == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1))
strong  == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ SF_<<x, y>>(Step(0, 1))
both    == Start(0, 0) /\ [][cycle]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1)) /\ SF_x(Reset)
bullets == /\ Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1))   \* one item per line
```

- **Source to output.**
  - A `#guard` shows that the parser reads the bytes as the authored trees.
  - `source_trees` shows by `rfl` that the quoted inputs hold exactly those
    trees.
  - `fair_parts`, `other_parts` and `bullets_parts` re-read every part from
    the quoted bodies in the kernel: the operands and their sites, each
    clause's kind, action and subscript, `both`'s named `Next` and named
    `Reset` clause, and the list's items. Each reader rejects the other layout.
  - The kernel decides the check for all four quoted forms.
- **Meaning.**
  - `parts_meanings` and `both_meanings` hold by `rfl`. The formulas follow
    from the general theorems, and `bullets_iff_fair` is
    `callBulletsSpec_sat_iff`.
  - `safety_not_fair` **separates safety from fairness.** Staying at
    `x = y = 0` satisfies the safety part of `fair` and violates `fair` and the
    list: `Step(0, 1)` stays enabled and is never taken. `x = 0, 1, 1, …`
    satisfies both.
  - `both_needs_reset`: `x = 0, 1, 1, …` satisfies `fair` and the safety part
    of `both`, but violates `both`, because `SF_x(Reset)` fails.
  - `strong_implies_fair`.
- **Compiled controls.**
  - Certified: `WF`, `SF` and two clauses; state and `LET` actuals; the
    fairness subscript `x`; a named fairness action; two bulleted clauses.
  - Each layout's entry point rejects the other layout. `SpecCall` and
    `FairApply` give `fair` no certificate.
  - The level check rejects `Step(0, 1)`, `Begin(0)` or `Start(x', 0)` as
    `Init`, in either layout. A wrong arity does not resolve.
  - Every shape listed under *Not admitted* gets no certificate.
- **Kernel controls (`decide`).**
  - **An altered action:** swapped actuals, the call retargeted to `Start`,
    or the named `Reset` in its place is rejected.
  - **The clause kind:** `WF` recorded as `SF` or `SF` as `WF` is rejected,
    and the `fair` and `strong` certificates do not cross.
  - **A wrong subscript:** the fairness subscript reversed or shortened, or
    the box subscript reversed, is rejected.
  - A dropped or duplicated clause, `both`'s clauses reversed, crossing
    between `fair` and `both`, and a form of the other layout under each walk
    are rejected.
  - Both inputs accept each other's forms under their own walk, because the
    two layouts compile to the same predicates. The readers keep them apart.
  - **Action-level `Init`, discriminated:** use `Step(0, 1)` and its compiled
    predicate as both operands. The check without the `Init` gate accepts the
    form, clause included. `certifies` rejects it.
- **Mutations.** Each of these broke the build:
  - dropping the per-clause check from `certifiesRev` (the proof);
  - accepting any base form (the proof);
  - flipping the expected verdict of the kind control (the regression).

**Genuine export.** The same entry point certifies `fair` and `strong` in
the byte-for-byte Quint export
[CallFair.tla](../../../tests/semantics/tla-quint/CallFair.tla). Its
parenthesized layout parses to the admitted infix tree.
[CallFair.lean](../../../tests/semantics/tla-quint/CallFair.lean) relates the certified
formulas to a typed reference system.
[Details](tla-quint-import.md#a-genuine-export-with-parameterized-actions-and-fairness)

### Outside the theorem

- These are not proved; they are validated output by output: the parser, the
  resolver, the level check, `calleeOf`, `SpecCallFairInput.ofRegistry` and
  the compiled lowering. The kernel starts from the quoted resolved input. The
  step from bytes to trees is a compiled `#guard`, and the reference table is
  trusted.
- The Quint exporter is unverified. `CallSpecFair.tla` is authored.
  `CallFair.tla` is genuine exporter output, checked for that one export.
