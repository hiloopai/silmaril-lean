# Bounded Python response/SOS bridge

## Scope and contract

`Silmaril.Languages.Python.Symbolic.Response.Thms` is an opt-in header. It
connects the existing checked generator's suspended range-pull continuation
(`Core.Closure.Generator.decide`, `Frame.write`) to positive ground SOS rules.
The machine relation is inductive; it is not an executable-equality definition.

The finite heap is a list of generator locals. A concrete stateless service
has type `Heap → Nat → Option Local`. A step consumes exactly an incoming
`Reply.value`, requires an already allocated cursor and an accepted response,
and requires the existing partial slot write to succeed. It retains the exact
heap and residual frame, including locals, loop suffix, pending outer clauses,
and resume slot. No allocation, cursor advancement, registry mutation or other
service effects are modeled. Allocation eligibility here means only
`cursor < heap.length`; it does not assert an allocation correspondence theorem.

The structured SOS judgments separate response eligibility, partial write
success, and the machine step. `step_iff_derivation` proves both directions for
every incoming reply and exact source/target memory. `actual_continuation`
connects successful writes to the request and continuation produced by the
existing generator decision function. `candidate_complete` extracts the active
loop, incoming value and exact residual witness. `valid_iff_derivation` connects
the decidable candidate condition to that derivation and suspension witness.

`answers` checks a finite candidate list. `answer_coverage` requires explicit
answer encodability in the supplied schedule: each desired complete candidate
must occur at some tick. It preserves the response value and residual, not just
a rule-tree shape. It does **not** construct a universal encoder, a dovetailing
search, substitutions/unification, or fair solver enumeration. The starvation
control shows why answer presentation cannot be omitted.

## Acceptance checks

```sh
lake build --wfail +Silmaril.Languages.Python.Symbolic.Response.Examples
```

`Examples.lean` proves a suspended response derivation with a retained yield
suffix, a control accepted after dropping definedness but rejected by the real
checker, nonexistence of its matching certificate, finite answer coverage and
starvation under a schedule repeating another candidate. All evaluation uses
kernel `decide`, never `native_decide`. Printed axiom reports audit the response,
negative certificate, and coverage theorems.

No compiler/source entry behavior, admission, supplies, runtime imports or
existing public roots change. This is a new bounded structural bridge on the
current finite generator representation, **not** a verbatim port of the legacy
106+4 schemas or general legacy machine/interpreter correspondence. It excludes
exhaustion, exceptions, other requests, effectful dispatch and source codecs.

## Constructive enumeration increment

`Silmaril.Languages.Python.Symbolic.Response.Enumeration.Thms` is a separate,
opt-in header. Given a constructive `Encodable Code` and a value presentation
`Code → Local`, `through` visits every natural code below a supplied bound.
Each decoded value reconstructs the active loop and exact residual using the
existing partial frame write, then runs the complete candidate checker. Invalid
decodes, undefined writes and rejected responses do not stop later codes.

`through_sound` establishes candidate validity; the prior `valid_iff_derivation`
then provides an actual SOS derivation. `through_complete` proves that any valid
complete candidate whose value is represented by `code` occurs at every bound
strictly greater than `Encodable.encode code`. `through_mono` preserves earlier
answers as the bound grows. `step_coverage` specializes this to actual machine
steps, retaining the incoming value and exact residual heap/frame. It assumes
only value encodability, not a fair schedule or an encoding of residual frames.

The example uses natural codes for nonnegative integer values, with a reply at
code 7. It proves that rejected earlier codes do not block that exact answer at
bound 8, that a constant-code probe starves it at every bound, and that undefined
writes never produce an answer in the checked example prefix. This is a genuine
finite-prefix enumerator, not a general unifier or solver, and it supplies no
default codec covering all `Local` values. Such coverage must be supplied via
the explicit code presentation. Duplicate presentations may emit duplicates;
there is no claim about search complexity or effectful services.

```sh
lake build --wfail +Silmaril.Languages.Python.Symbolic.Response.Enumeration.Examples
```

## Public references

- [Legacy source-machine completeness at cc9b669](https://github.com/hiloopai/silmaril/blob/cc9b669ac91832336c04eac000dbc9cf34913bd9/Silmaril/Python/Symbolic/SourceMachineCompleteness.lean): response quantification and residual-witness contract.
- [Legacy symbolic search](https://github.com/hiloopai/silmaril/blob/cc9b669ac91832336c04eac000dbc9cf34913bd9/Silmaril/Foundations/Operational/SymbolicSearch.lean): the broader answer-fairness target, not claimed here.
- [Python yield expressions](https://docs.python.org/3/reference/expressions.html#yield-expressions).
