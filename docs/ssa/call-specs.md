# Function contracts with outparameters and observable replies

A caller can specify a mathematical result once, then use the same predicate
for a pure function, a call that writes to memory, or a typed term. Start with
the [calendar client][calendar] for conversion and frames, or the [Hoare and
SSA client][client] for selected code and a clock oracle.

## State the contract and prove it

Import [Semantics.CallSpec.Thms][laws] and open `Silmaril.Semantics.CallSpec`.
In the [definitions][defs], `Spec A B` pairs an admission predicate with a
relation on the original argument and the result. Use `HasSpec key A B` to
name it. The key determines the types. A key can be a symbol, a configuration
or an existing syntax node. Independently prove `(spec key).Holds f`.
Neither this class nor the layout class contains a correctness field.

| To do this | Use |
| --- | --- |
| Specify equality to a mathematical function | `Spec.graph`, `Spec.graph_holds` |
| Restrict inputs or weaken the result test | `Spec.Holds.consequence` |
| Feed a result to another call | `Spec.Holds.seq`, `Spec.seq_assoc` |
| Attach an exact event list, including an empty list | `Spec.Holds.record` |
| Concatenate observations in call order | `Spec.Holds.seqEvents`, `seqEvents_assoc` |
| Read an entry snapshot and publish selected outputs | `OutParams`, `Spec.Holds.out` |

The precondition of `s.seq t` requires **every** result allowed by `s` to
satisfy the precondition of `t`. The postcondition witnesses one intermediate
value. A contract alone need not have any results. A proof of `s.Holds f`
supplies one on every admitted input. For instance, the clock contract
produces a valid stamp, so a continuation requiring validity is admissible.

## Specify an output layout

`OutParams key I L V A B R` describes how an argument of type `I` and a
store `L → V` give a pure input of type `A`. The logical reply of type `B`
determines a return of type `R` and, with the argument, a list of writes.
`runOut` computes the reply before changing the store. `Spec.out` hides
the logical reply while constraining the return and the **entire** final store.

- `commit_append` applies two batches in order. `commit_last` reads back
  the last assignment to a location regardless of earlier aliases.
- `commit_two_iff` says both outputs read back exactly when equal locations
  imply equal values. Conflicting writes to one cell leave the later value.
- `Spec.resource` retains the reply. Use `Spec.resource_frames` with
  [`Resource.Contract.seq_frames` and `Frames.assertion_iff`][resource] to
  preserve observations or predicates outside the combined write footprint.

Locations are total, homogeneous logical cells with decidable equality.
Frames compare endpoints. The model has no byte overlap, allocation, pointer
validity, concurrent interference or transient-write observations.

## Julian Date and the clock

[Numeric.JulianDate][jd] uses the [proleptic Julian calendar][chronology].
`Stamp.Valid` requires an integer astronomical year, month 1–12, a day
from 1 through the month length, and an integer second in 0–86399 from
midnight. Every fourth year is leap, including year zero (1 BCE).

`encode?` accepts a candidate stamp and returns ticks, each exactly 1/86400
day. The [conversion laws][jd-laws] give rejection iff the stamp is invalid
and success at tick `t` iff `decode t` recovers the stamp. Every signed tick
decodes to a valid stamp. The contract admits all candidates so rejection
is also specified. The Unix epoch is JD 2440587.5. At noon on any valid
Gregorian date, relabeling it and encoding gives exactly 86400 times its
[reference integral Julian day number][gregorian].

`Split` reads seconds from one cell, then writes the floor of JD and the
nonnegative seconds within that noon-based day. At the Unix epoch these
are 2440587 and 43200. Rejection returns false and leaves the whole store
unchanged. `split_readback_iff` includes output aliases. `split_reconstruct`
recovers the tick for distinct outputs, even if one overwrites the input.

`now` takes an explicit signed Unix second. `now_post_iff` fixes the
singleton clock event and the unique stamp re-encoding to `epoch + seconds`.
`nowInto` also saves the raw reply if given a destination. `nowInto_cell`
covers every location, including the case of no destination.

The [US Naval Observatory][usno] describes the noon origin and day fraction.
[POSIX.1-2024 §4.19][posix] supplies the epoch and uniform day convention.
The signed extension to arbitrary years is a mathematical choice. There is no
host clock, clock accuracy or monotonicity assumption, time-zone conversion,
leap-second table, historical cutover, floating-point rounding or conversion
between physical time scales.

## Interpret typed code

The [Hoare adapter][hoare] uses the existing `Execution` and `Selection`.
`total_iff` equates pure correctness with typed total correctness.
`selected_iff` does the same for a syntax whose meaning is defined by a
selection into functions. Use [simulation][implementation] to compare an
independently interpreted implementation.

Use [`Bundle.Valid`][bundle] for the same certificate type as the prefix
grammar library. For a family with one input and result type, `entries_iff`
turns pointwise proofs into a bundle over `Bundle.functions` and back.
For heterogeneous interfaces, use `sentence` and `sentence_iff` at each
key. The typed client certifies encoding, Unix conversion and clock reads in
one bundle, then reindexes it by an arbitrary selector. It also certifies
every split layout in a homogeneous bundle. Neither requires a new object
representation.

[Neel Krishnaswami][notice] authored the λ_iter syntax and relational
semantics used by the [SSA adapter][ssa]. `select` interprets arbitrary unary
pure terms. `applyArg_total_iff` specializes selection to an application.
The effectful term `readThen` binds one reply and returns it alongside the
pure result. `mem_outcomes` proves that its denotation contains exactly
`(a, f a)` for allowed replies `a`. A singleton pins a replay. An empty set
gives no outcome. This relational result does not establish liveness of an
external clock or verify a compiled binary.

## Run and check

Use the repository's pinned toolchain and dependencies. The [replay
client][clock] takes an integer, saves it in cell 2 and splits the resulting
stamp using cell 0 as both input and output. The calendar client proves
reconstruction and preservation of cell 2 for all replies and initial stores.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.CallSpec.Thms +Silmaril.Numeric.JulianDate.Thms"
lake env lean -DwarningAsError=true --run tests/call-spec/Clock.lean -1
lake env lean -DwarningAsError=true tests/call-spec/Calendar.lean
lake env lean -DwarningAsError=true tests/call-spec/Client.lean
lake env lean -DwarningAsError=true tests/call-spec/Audit.lean
lake env leanchecker --fresh Silmaril.Numeric.JulianDate.Thms
lake env leanchecker --fresh Silmaril.SSA.CallSpec.Thms
```

[defs]: ../../Silmaril/Semantics/CallSpec/Defs.lean
[laws]: ../../Silmaril/Semantics/CallSpec/Thms.lean
[resource]: ../../Silmaril/Semantics/Resource/Thms.lean
[jd]: ../../Silmaril/Numeric/JulianDate/Defs.lean
[jd-laws]: ../../Silmaril/Numeric/JulianDate/Thms.lean
[chronology]: ../projects/numerics/julian-chronology.md
[gregorian]: ../projects/numerics/gregorian-date-conversion-references.md
[hoare]: ../../Silmaril/Logic/Hoare/CallSpec/Thms.lean
[bundle]: hoare-bundles.md
[implementation]: hoare-implementations.md
[ssa]: ../../Silmaril/SSA/CallSpec/Thms.lean
[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
[calendar]: ../../tests/call-spec/Calendar.lean
[client]: ../../tests/call-spec/Client.lean
[clock]: ../../tests/call-spec/Clock.lean
[usno]: https://aa.usno.navy.mil/faq/JD_formula
[posix]: https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19
