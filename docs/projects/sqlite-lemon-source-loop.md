# SQLite Lemon source loop

[Source rules](../../Silmaril/Formats/Lemon/Runtime/SourceLoop/Defs.lean) ·
[Generic simulation](../../Silmaril/Formats/Lemon/Runtime/SourceLoop/Thms.lean) ·
[SQLite profile theorem](../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/SourceLoop/Thms.lean) ·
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

## Check

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Thms
```

The SQLite Lemon target list also includes the theorem for `make check`
and `make sqlite-lemon-check`. Native trace tests continue to exercise the
fixed-depth fixture and both pinned SQLite profiles through their separate
differential checks.
