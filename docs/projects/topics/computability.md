# Automata and computability

[All projects](../README.md)

[Languages and automata](#languages-and-automata) ·
[Pushdown systems](#pushdown-systems) ·
[Machines and complexity](#machines-and-complexity)

## Languages and automata

See [acceptance](../../accept.md) for the shared definitions of languages, checkers and
verdicts. The [cellular automata](../cellular-automata.md), [Life](../life-universality.md) and
[Rule 110](../rule110.md) guides cover discrete dynamics.

- **[Languages](../languages.md)** — Named languages over typed domains (bytes, Unicode,
  numbers, trees): Lean definitions, formats, interpreted Wasm artifacts, set operations,
  regular expressions over monoids, measure restrictions; the standard membership, inclusion,
  equality and bound problems; the explorer's Languages page.
- **[Stream languages](../stream-languages.md)** — Finite-or-infinite words and ∞-languages over
  Mathlib's `Language` and CSLib's `ωLanguage`; chunk streams with empty chunks, their unique
  limits, progress, rechunking and the relation to `ωSequence.flatten`; safety and liveness
  verdicts of chunk-boundary monitors.
- **[Finite machines](../automata.md)** — Finite named types and the `silmaril_finite` command;
  typed, relational (CSLib LTS) and unlabelled machines; JSON/TOML machine documents with
  canonical identity; categories (typed ≃ JSON), the machine institution, verified
  reachability/simulation/bisimulation, the `machine` record kind, shapes and explorer page.
- **[Conjunctive grammars](../conjunctive-grammar.md)** — Positive conjunctive grammar syntax
  with a least, finite derivation semantics, the explicit empty-conjunction convention, a proved
  context-free embedding both ways, and the one-conjunct fragment characterized as exactly the
  context-free languages.

## Pushdown systems

- **[Pushdown automata](../pushdown.md)** — Nondeterministic generalized pushdown automata with
  ε-moves and multi-symbol stack replacement, exact word and final-configuration acceptance,
  executable finite witness runs, and a runnable context-free grammar construction with its
  language equality proved both ways.
- **[Alternating pushdown automata](../pushdown-alternating.md)** — Existential transitions and
  universal branching groups over the same transition data, acceptance as a finite proof tree
  with checkable tree witnesses, explicit empty-universal-group and dead-end conventions, and a
  proved conservative embedding of ordinary pushdown automata.
- **[Alternating pushdown systems](../alternating-pushdown-systems.md)** — The standard
  single-symbol-pop alternating pushdown system with its finite AND-tree reachability, and a
  proved two-way reduction of full-input acceptance of one fixed word to reachability, with the
  head position baked into the control and position and rule-count bounds.
- **[Saturation for alternating pushdown systems](../apds-saturation.md)** — Alternating word
  automata with finite-word acceptance and prefix composition, an executable saturation round
  with proved edge and round bounds, soundness and completeness both proved by a local-validity
  interpretation, and the resulting executable reachability decision procedure.
- **[APDA decision bridge](../apda-decision-bridge.md)** — The fixed-word reduction's target set
  compiled to a target P-automaton for all three full-input acceptance modes, with the solver
  relativized to the roots in scope, and an executable decision of alternating pushdown
  acceptance on supplied words.
- **[Pushdown reachability solver](../pds/README.md)** — Follow the proof from the encoded query
  through validation, saturation and the EXPTIME upper bound.

## Machines and complexity

See also the [complexity classes](../complexity-classes.md),
[binary lambda encodings](../binary-lambda-encodings.md) and [Collatz17](../collatz17.md)
guides.

- **[Busy Beaver machines](../busy-beaver.md)** — Checked machine notation, exact first-halt
  time, and proved CSLib configuration-graph and Mathlib TM0 bridges.
- **[Counter machines](../counter-machine.md)** — Deterministic k-counter (Minsky) machines:
  executable step and run, exact first-halt times, determinism and a time-to-space bound, and
  the two-counter specialization with a proved behaviour-preserving bridge.
- **[Two-counter arithmetic macros](../counter-machine-arith.md)** — Multiplication and division
  by a fixed constant as two-counter fragments with exact entry/exit, cost and preservation
  contracts, composed into a non-destructive divisibility branch.
- **[Deterministic capped-space decision](../capped-space.md)** — Checked finite-configuration
  cutoff and exact acceptance under a peak cap, with an executable example.
- **[ZFC proof-search machine](../zfc-proof-search-fixture.md)** — Wade’s exact 549-state table,
  typed named-table parser and bounded source trace regressions.
- **[Halting spectra](../halting-spectra.md)** — Exact recursively enumerable and effective
  decidability characterizations for fixed Nat-input programs, and equivalence with computable
  families on blank input.
- **[Uniform halting clocks](../uniform-halting-clocks.md)** — Checked TM2 preparation and
  bounded simulation for polynomial and exponential clocks on canonical binary and unary Nat
  inputs.
- **[Finite-model spectra](../finite-spectrum-nondeterministic.md)** — Nondeterministic word
  program with spectrum acceptance and singly exponential time on every branch, plus a CSLib
  write loop on a prepared clock.
