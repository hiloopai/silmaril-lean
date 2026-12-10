# Pushdown reachability solver

[All projects](../README.md) · [Automata and computability](../topics/computability.md)

For the end-to-end result, start with the [raw solver](../pds-raw-solver.md). The stage
descriptions below record what each step establishes in isolation. Later steps discharge some of
the earlier assumptions.

[Solver and cost model](#solver-and-cost-model) ·
[Query encoding and decoding](#query-encoding-and-decoding) ·
[Validation](#validation) ·
[Query preparation and saturation](#query-preparation-and-saturation)

## Solver and cost model

- **[The raw PDS solver](../pds-raw-solver.md)** — One TM2 program on raw bits: the semantic
  validator, the packer and the prepared query machine joined by a proved shared-stack embedding
  (the packer's frame **is** `wProgram`'s `cand`, state `St × WSt`, labels with an answer read),
  retargeting only the packer's handoff. Exact runs plus two transitions of overhead. Repeated
  declarations are normalized on the machine before the handoff. So every validator rejection
  returns `false` within its polynomial, and every valid query returns the exact reachability
  answer within `2^(1024(|bits|+1))`. That proves `Task.rawSolver` and, unconditionally,
  `EXPTIME` for `natLanguage rawReach`. No hardness is claimed.
- **[Raw bit lists as numbers, to `EXPTIME`](../pds-represent.md)** — A lossless sentinel coding
  of arbitrary raw bit lists as numbers under the real `Nat.bits` order, with an exact iff for
  the represented language and `0` rejected. A three-phase finite-stack wrapper strips the
  sentinel in exactly `2 m + 4` transitions and hands over to any raw `Program` with its answer,
  so a raw decider of either clock kind gives `HasTimeDecider` for the binary encoding, and
  `Complexity.EXPTIME` in particular. For the PDS raw language the class statement is
  conditional on the unproved raw solver (`Task.rawSolver`). An unconditional instance covers
  the unary reader.
- **[Obligation-set dynamic program](../pds-obligation-table.md)** — One canonical obligation
  table per suffix computed right to left, an incremental fold that deduplicates at every step
  instead of materializing a Cartesian product, proved equal to the original semantics, with
  per-step cardinality and an explicit proved cost recurrence.
- **[Fast solver, wired in end to end](../pds-fast-solver.md)** — The optimized round iterated
  with an early stop and a fuel it provably never exhausts, final membership as one Boolean per
  state per stack suffix instead of a branching recursion, fixed-point transfer to the
  specification solver up to edge membership, and the pop-one APDA decision re-run on the
  optimized path in all three acceptance modes.
- **[Charged cost model for the solver path](../pds-charged-cost.md)** — An instrumented
  evaluator of the whole optimized path with erasure theorems to the solver's own functions,
  every list operation charged and atom comparisons left as a parameter, a size parameter over
  states, letters, system syntax, base automaton and query stack, and a proved
  single-exponential bound for the round, the loop, the final membership and the whole path.

## Query encoding and decoding

- **[The query on finite encoded input](../pds-encoded-input.md)** — A four-token unary encoding
  of the solver's reachability query with an executable decoder, roundtrip and unambiguity,
  decidable validity checks standing in for the solver's structural hypotheses, every size
  parameter bounded by the encoded length, specified behaviour on invalid strings, and a charge
  bound for the solver core that is single-exponential in the input length with a justified
  index-comparison charge.
- **[The encoded checker](../pds-encoded-checker.md)** — Charged decoding and validation with
  polynomial bounds in the token length for successes and every malformed input, early rejection
  and no candidate-edge enumeration, a validation strengthened to the solver's side conditions
  so the accepted strings are exactly the valid encodings of true reachability instances, and a
  single-exponential total charge.
- **[Machine bridge: the checker's first stage](../pds-machine-bridge.md)** — A real
  `Turing.FinTM2` — the model the complexity classes quantify over — implementing the decoder's
  unary number reader, with its terminator, rejection and remainder behaviour proved against the
  encoded decoder, an exact and a worst-case transition bound on valid and malformed input, the
  token-to-bit coding with roundtrip, and the standalone stack convention distinguished from the
  `Program` initializer.
- **[Stage sequencing and a Boolean-input reader](../pds-bit-stage.md)** — A reusable exact-step
  sequencing lemma for runs of an arbitrary TM2 over shared finite stacks, and a `FinTM2` whose
  input alphabet is `Bool` — so the `Program` initializer starts it directly — reading bit pairs
  in place with the encoded suffix preserved, proved to produce the same decoder outcome as the
  token stage, with exact and linear transition bounds including truncated and odd input.
- **[Machine control for length-prefixed fields](../pds-list-stage.md)** — A reusable
  label-lifting construction with a step-for-step run simulation, so a separately written stage
  embeds into a larger machine, and a `FinTM2` with real control flow — shared statement
  builders for the unary fields and a counted loop over a work stack — reading a length-prefixed
  list field with exact transition counts, a framed finite-alphabet output, the suffix
  preserved, and a linear halting bound on truncated, malformed, empty and suffixed input.
- **[Sequencing compiled fields](../pds-field-schema.md)** — Observation equivalence for the
  field machine — determinism of the halted observation plus rejection wherever the
  specification fails, so it accepts exactly the decodable strings with the exact framed output,
  suffix and step count — and a generic unary field with a one-transition continuation
  convention, sequenced with the field machine to read an actual production of the encoded
  grammar with a linear bound on all inputs.
- **[The query grammar, compiled to a machine](../pds-grammar-compiler.md)** — A verified
  compiler for the encoding's schema — unary atom, tagged branch, product, and a counted list
  over an arbitrary compiled element — with one counter stack per nesting depth and the consumed
  bits echoed in reverse as a proved denotation, used to compile all seven fields of the encoded
  query into a `FinTM2` that accepts exactly the complete encodings, agrees semantically with
  `decQuery`, has a linear transition bound on every bit string, and hands a validation stage a
  known configuration.

## Validation

- **[Work stacks and a semantic validator](../pds-work-stacks.md)** — Reusable machine
  operations with exact counts and frame theorems — copying and duplicating tallies, clearing,
  comparing serialized indices with their tags, restoring the echoed input, and reading a
  serialized state into tallies — used to decide one conjunct of the encoded checker's validity
  (the queried state is declared) on every bit string with a quadratic bound, distinguishing
  malformed encodings from out-of-scope ones, and the decoder's restore continuation that hands
  a second traversal its input.
- **[One machine: decode, then check the root scope](../pds-integrate.md)** — The decoder teed
  at the queried state's two labels, a completeness check and a restore at its finish, and a
  second traversal that scans the declared states against the tallied key — a single `FinTM2`
  accepting exactly the complete query encodings whose queried state is declared, with an
  arbitrary-bit iff, a quadratic halt bound, three distinguishable rejections, and a stated
  handover format for further conjuncts.
- **[A table scan a field loop can call](../pds-table-scan.md)** — A bounded membership scan
  over the declared-states table, callable from inside a traversal and returning to a
  continuation with the key, the table, the whole encoding and **every other counter** preserved
  — the work-stack counter states generalized over an arbitrary base to make that possible —
  used by a rescanning round loop over a site-indexed copy of the grammar's first fields to
  decide a genuinely repeated nested conjunct of the encoded checker's validity (every rule's
  source state is declared) on every bit string, with full-input syntax rejection, immediate
  rejection of an undeclared key, the encoding intact at acceptance and a cubic halt bound.
- **[A complete validator clause](../pds-clause.md)** — Passes that compose — each reads the
  whole encoding and hands the next the configuration it was given, with a sequencing theorem
  for the conjunction — a generic sweep built from a table scan called from a traversal, table
  selection by a prelude and an item reader (declared states, or the alphabet), **tagged** keys
  read with the tallying state field and a verdict that can test the key's tag, and six composed
  sweeps deciding the checker's `ruleOk` in full for every rule and the edges' source, letter
  and obligation conditions (membership and `edgeNoRoot`) for every edge, with a source-level
  iff, full-input syntax rejection, the encoding intact at acceptance, a uniform explicit
  polynomial bound, and a spec-only characterization of the canonicality conjunct that is left.
- **[Canonicality, decided](../pds-canon.md)** — A lockstep walk inside the validator machine —
  the declared states read one at a time against one edge's obligation list and a cursor into
  it, with a table scan whose table is **that edge's** list (an index-dependent prelude, framed
  over three live indices) and a compare that reads the obligation **at the cursor** — deciding
  `Checker.edgeOk`'s canonicality conjunct exactly, order and multiplicity included, as a
  seventh composed pass with a quartic bound.
- **[Deduplication, decided](../pds-dedup.md)** — Every two edges told apart in the same FinTM2
  — the whole source (tag and index), the letter, and the obligation lists through the declared
  states, which is faithful on canonical lists — so the composite machine's language is
  `q.edges.Nodup` exactly, and with it four of `Checker.valid`'s six conjuncts; eight site
  copies reusing the canonicality pass's walk and scan, one bit of state kept in the program
  counter, and a quintic bound.
- **[The validator, complete](../pds-validator.md)** — `Checker.valid` decided by one FinTM2 —
  the final states' scope and the queried root's tag and scope as a ninth and tenth composed
  sweep, the root's `Sum.isLeft` read off the key's tag with the mirror of the flag verdict, and
  the traversal prefixes that reach the encoding's fifth and sixth fields — with a source-level
  iff for all six clauses, the coded-token statement that the machine accepts exactly the
  encodings of valid queries, malformed and trailing input rejected by the same theorem, a
  uniform explicit polynomial bound, and the composed `Pass` plus preserved input a continuation
  would be handed.
- **[The validator as a preflight](../pds-preflight.md)** — The whole semantic validator spliced
  in front of any compatible downstream machine, which shares its input, echo and counter
  stacks. Only the success halt becomes a jump, so the downstream entry is reached in exactly
  the validator's accepting transition count, on the restored bits with every other stack clean.
  Every syntax and semantic rejection halts as before. Instantiated with the raw packer, with
  kernel-run valid and invalid regressions. No reachability claim.

## Query preparation and saturation

- **[Normalizing declarations for the prepared machine](../pds-normalize.md)** — A pure
  first-occurrence deduplication of the declared states, with obligations re-filtered against
  it. Every `Checker.valid` query becomes `PreparedValid`, as `query_machine_uniform` and
  `wordAccepts_of_caps` need, with the same acceptance and reachability through a
  membership-only coupling and a frame that does not grow. The prepared machine on the
  normalized frame decides the original query within the original frame's single-exponential
  bound.
- **[Raw query packing on a machine](../pds-pack.md)** — From the actual raw `encQuery` bits,
  #7500's own field kernels read the declarations and letters, and a reusable length-prefixed
  record writer turns each field's echo into canonical records (`stateStore`, `letterStore`) on
  `WSym` record stacks. The run is one exact `RunsTo` to the rule list's entry with the unread
  bits retained, matched against #7936's `rawFrame` regions. A second tranche continues through
  the nested rule list (targets and replacement words) with a plain token writer, so the frame's
  exact counted rule region is written and the run reaches the edge list's entry. A third
  tranche packs the edges with a per-edge writer (count echo dropped, each whole edge's echo
  onto scratch, transferred onto an accumulator with its separator, the accumulator reversed
  once more), so `Store.edgeStore` of the edges **as read** (obligation order and duplicates
  kept) is written and the run reaches the final-state field. Malformed input rejects inside the
  field. A proved finite-stack wiring (`Wire`) carries grammar runs onto the extended stacks
  with exact step counts. A fourth tranche packs the finals, queried state and stack word and
  runs the complete-input check. So from **any** raw bits with `rawQuery bs = some q` the
  machine reaches syntax success in exactly `fullCost q` transitions, with every prepared-frame
  region written and the input exhausted, and any bits with `rawQuery bs = none` reject within
  `4·|bits|+7`. No validity check runs on the machine. A fifth tranche physically assembles the
  regions with their marks into `Store.queryFrame` on one stack, reaching a handoff with every
  other stack empty in at most `5·|bits|+24` transitions and with a frame of at most
  `(|bits|+12)/2` symbols. Composition with `wProgram` is the next phase.
- **[A mutable work store](../pds-store.md)** — A FinTM2 stores encoded edges, generates
  candidates from a frozen table and decides a prepared reachability query. See the
  [implementation stages and bounds](work-store.md) for the individual runs, regressions and
  assumptions.
