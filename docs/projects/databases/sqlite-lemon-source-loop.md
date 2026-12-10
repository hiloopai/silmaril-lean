# SQLite Lemon source loop

[Source rules](../../../Silmaril/Formats/Lemon/Runtime/SourceLoop/Defs.lean) ·
[Generic simulation](../../../Silmaril/Formats/Lemon/Runtime/SourceLoop/Thms.lean) ·
[SQLite profile theorem](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/SourceLoop/Thms.lean) ·
[Pinned Lemon template](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lempar.c#L860-L1083)

`SourceLoop.Step` is a relation for one iteration of the pinned `Parse` loop
under `YYNOERRORRECOVERY` without `YYERRORSYMBOL`. It carries the loop
variable `yyact` separately from the stack. A `SourceLoop.Returns` witness
records successive iterations against the original input, including the
iteration that exits. The source rules are stated in terms of transitions
and hook premises.

| Template path | Source model |
| --- | --- |
| Entry | Store the extra argument and initialize `yyact` from the initial stack top or the sentinel. |
| `yy_reduce` | Split the live stack into the RHS and the exposed base. Call the rule hook on the RHS and original lookahead, replace the RHS with the LHS, and set both `yyact` and the new stack entry's control from the exposed base's goto. |
| `yy_shift` | Store the original major and minor, using the decoded target, which can be a pending reduction. End this call. |
| `yy_accept` | Remove the root, then call the accept hook from the sentinel. |
| Syntax error | Call the syntax-error hook, then destroy the original input. Leave the live stack in place. |
| Stack overflow | For a shift, roll back the attempted increment before destroying existing entries. For an empty RHS, check capacity before any reduction hook. In either case, destroy live entries top first, then call the overflow hook. |

`SourceLoop.runPush_iff` relates the source loop to the bounded interpreter
in both directions. A source return within the supplied decision budget gives
an identical report. Every completed interpreter report admits a source
return within that budget. Equality includes the halt reason, stack, parser
bindings, world and ordered events. `Profile.sourcePush_iff` composes this
with the emitted-table theorem for each pinned SQLite profile.

## Common boundary

Both semantics take decoded decisions and gotos from the same abstract
machine. The [emitted-source certificate](sqlite-lemon-emitted-control.md)
supplies the machine equality used in the SQLite theorem. Table code
arithmetic, numeric stack encodings and the validity of the C addresses are
outside this loop simulation. The stack abstraction is top-first with an
implicit permanent sentinel. Capacity includes the sentinel, and the
initial stack must fit. Shift targets and reduction gotos must be valid.
This domain also excludes shifting EOF, an underflowing reduction and an
accept from a stack other than one root over the sentinel.

The model treats semantic actions and destructors as abstract hooks that
preserve stack shape, control, symbol identities and parser bindings.
They supply semantic results, world updates and observations. The model
assumes that growth fails at the abstract
fixed-capacity boundary. SQLite's native growable stack, C action bodies,
pointer arithmetic, instrumentation and the surrounding SQL driver are
outside the result. Interpreter fuel bounds the replay, including the
returning iteration. An exhausted or invalid report lies outside the
source return relation.

## Complete streams

`runComplete` takes ordinary token calls and an explicit EOF payload and
argument. It logs each call's original report and appends the events in call
order. Only an ordinary shift advances to the next call. Overflow, syntax
error, invalidity and exhaustion stop the stream. Exhaustion retains its
committed events and its own halt reason. An accept on an ordinary token
keeps the raw call report and yields an invalid stream summary, matching the
grammar runner. After all tokens shift, the final call supplies EOF.

`SourceLoop.sequence_iff` gives a bounded source return for each executed
call whenever all those calls return. The calls of any run are an exact
prefix of `runPushes` over the complete request list. With source witnesses
for the full list and acceptance at EOF, `accepted_replay` gives the same
reports and concatenated events as replaying the full list. Both results
have pinned-profile instances. [Sequence theorems](../../../Silmaril/Formats/Lemon/Runtime/SourceLoop/Sequence/Thms.lean) ·
[Pinned instances](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/SourceLoop/Sequence/Thms.lean)

For the syntax hooks and a fitting initial stack,
`Semantics.runCompleteSyntax_eq_run` identifies the summary with
`Semantics.run`, including early stops. Its result can be combined with the
existing grammar acceptance theorem by supplying that theorem's policy and
runtime agreement premises. [Syntax bridge](../../../Silmaril/Formats/Lemon/Semantics/Execution/SourceLoop/Thms.lean) ·
[Grammar acceptance](../../../Silmaril/Formats/Lemon/Semantics/Execution/Thms.lean)

### Source acceptance and syntax trees

`SourceAccepted` keeps the bounded source returns, every replayed call
report, the accepting EOF report, and the exact concatenated events. The
accepted summary has an empty stack. `sourceAccepted_iff` relates this
result to a policy derivation with a bound per call and a source tree whose
yield is the original token list. The tree and the observations are those
of the abstract syntax hooks and grammar, with ordinary grammar premises.
`not_sourceAccepted_of_exhaustion` excludes an exhausted run from the
acceptance relation.

`sourceAccepted_iff_of_queries` takes the reference `QueryAgreement`
certificate and a `QueryBridge` to the source table. The bridge
covers payload-free decisions, productions at policy occurrences, and
goto and target validity along policy edges. The theorem transports these
facts into the source table's policy agreement and applies the same
acceptance proof. This allows a sparse query certificate to supply the
reference premises. [Acceptance header](../../../Silmaril/Formats/Lemon/Semantics/Execution/SourceLoop/Acceptance/Thms.lean)

`Profile.source_stream_accepted_iff` closes the policy and query premises
for both pinned SQLite profiles. For each supplied positive fixed stack
capacity and per-call fuel, the decoded source loop accepts a complete
token list at explicit EOF with the given syntax trace exactly when the
checked policy has a `Stream` derivation at that capacity and within that
fuel. The derivation records its maximum decision count across calls and
a syntax tree whose yield is the original token list. The source witnesses
keep every call report and the same ordered abstract events. Exhaustion
remains a separate outcome.

The equivalence describes the checked committed policy at finite bounds.
Recognition of the unrestricted context-free grammar and native C
execution are outside its scope. An existential version follows by
quantifying over positive capacity and fuel and choosing fuel equal to the
derivation's maximum decision count in the reverse direction. This
consequence still quantifies over finite-stack derivations and has no
separate theorem in the public header.
[Pinned theorem](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/SourceLoop/Acceptance/Thms.lean) ·
[Query certificate](sqlite-lemon-emitted-bridge.md)

The fixed-depth native fixture, generated with the pinned template, checks
that shift and empty-rule overflow destroy the three live entries top first,
then invoke the overflow hook. It checks the exact recorded event order and
empty return stack. The corresponding Lean stream replay also checks
acceptance at EOF, early rejection, both overflows, and exhaustion after a
committed pending reduction with later calls still scheduled. [Fixture](../../../tests/formats/sqlite-lemon/fixtures/lemon-push.y) ·
[Trace checks](../../../tests/formats/sqlite-lemon/LemonPush.lean)

## Check

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Sequence.Thms \
  +Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Thms \
  +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Acceptance.Thms
```

The SQLite Lemon target list also includes the theorem for `make check`
and `make sqlite-lemon-check`. Native trace tests continue to exercise the
fixed-depth fixture and both pinned SQLite profiles through their separate
differential checks.
