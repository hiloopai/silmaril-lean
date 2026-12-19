# Combining label equations across scheduler choices

**Binary meet and existential hiding hold for three classes of
scheduler programs in [Neel Krishnaswami’s *ssa-v2*][question].**
For two consecutive calls, the matching order can change
with the input heap. All 123 rules remain available in the premise
proofs. Both unrestricted record questions remain open.

For recursive programs see [meet inside recursive handlers](feedback-meet.md).
The proof can keep a shared group of handlers inside a loop, even when
finite propagation fails on overlapping one-cell inputs.

## Try two heaps that require different orders

[Two programs][exchange-cells] ask for two bits. Both return 2 for
false, false and 3 for true, true. They handle the mixed replies
as follows.

| Replies in execution order | Reader | Other program |
| --- | --- | --- |
| false, true | Read the argument address | Return 0 |
| true, false | Read the address in the environment | Return 1 |

Fix these addresses at 6 and 9. With contents 0 and 1 respectively,
match the replies in order. With contents 1 and 0, exchange them.
[This client][exchange-client] proves the equation on the union.

```lean
module
import Silmaril.SSA.SchedulerRecords.Exchange.Cells.Thms

open SSA SSA.Ref SSA.SchedulerRecords.Exchange.Cells

example (φ ψ : Fx) :
    Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab exits (term true) (term false)
        ((record 0 1 φ).meet (record 1 0 ψ))) :=
  joined φ ψ
```

`sample` and `total` show that the inputs are inhabited and both
programs return. `neither` excludes **both** fixed orders on the union.
With contents 0 and 0, only the constant program can return 1.
`reject` then excludes the equation at every entry grade.

## A read reached only by mixed replies

[One program][history] returns the two scheduler bits with a number.
Only the sequence false, true reads the cell at the argument address.
The other program always puts zero in the packet. Both accept any
known number in that cell. At zero they agree. A second, disjoint
cell at an unspecified address can contain either 0 or 1.

```lean
module
import Silmaril.SSA.SchedulerRecords.History.Thms

open SSA SSA.Ref SSA.SchedulerRecords

example (φ ψ : Fx) :
    Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab History.exits (History.term true) (History.term false)
        ((History.record 0 φ).meet (History.record 1 ψ))) :=
  History.joined φ ψ
```

[`History.side`][packet] uses the typed heap read equation.
`History.sample` exhibits the input at addresses 6 and 9.
`History.hide` hides the spare cell’s address. With a single cell
containing 1 at the argument address, `History.uniform` still proves
both constant-reply comparisons. `History.reject` excludes the original
equation. The packet (false, true, 1) can then come only from the reader.

## What the two rules ask for

See `notes/lab-assertions.md` §§4.1, 4.11 and
`notes/lab-assertions-theory.md` §1.9 at
[`1eabe0e321b0c303a8405ad3c13431e4d40012a0`][pin].
Write `D` for derivability in the [base calculus][rules].

* **Meet.** From `D (.eqLab L t u M)` and `D (.eqLab L t u U)` derive
  `D (.eqLab L t u (M.meet U))`. At an arrow the entry condition is
  `P.or Q` and the grade is `φ.both ψ`. Exits and programs stay fixed.
* **Hiding.** From `D (.eqLab L.wk t.wk u.wk B)` derive
  `D (.eqLab L t u B.ex)`. Only the entry assertions and premises
  may mention the new logical variable. The programs, exits and grades
  outside the binder are independent of it.

[Semantic validity][semantic] already has both closure properties.
The new results construct finite derivations. Use `HeapTypicality.effects`,
an infinite name type with decidable equality, and the [five contracts][specs]
for reading, writing, allocating, freeing and scheduler choice.
`Std.specs` has no region equations. [`RuleCorrespondence.baseSpecs`][table]
adds fourteen schemas with semantic typing requirements.

## Choose a proof

| Entry program | API in `SSA.SchedulerRecords` | Equation table |
| --- | --- | --- |
| One leading physical choice, possibly disguised by independent ordinary rewrites | [`meet`, `ex`, `replies_iff`][api] | Empty |
| Any finite tree of observable choices | [`Observable.meet`, `.ex`, `.bare_iff`][observable] | Empty |
| Same tree test, neither original endpoint allocates | [`Observable.meet_heap`, `.ex_heap`][observable] | Fourteen typed schemas |
| Two consecutive queries, distinguishable by the number of true replies | [`Exchange.meet`, `.ex`, `.label_iff`][exchange] | Fourteen typed schemas |

**One query.** Supply a separate ordinary `LEqv` rewrite for each
endpoint to [`scheduled`][defs]. For a lambda starting with `.ch`,
`head` builds the rewrite by specializing its continuation to each bit.
For each reply both handlers must use only the four real heap actions.
Either both are loop-free or [one returns][runs] on some admitted
heap for each enabled environment and entry. Check this at the
conclusion’s record. Different replies may use different returning sides.

[Uniform resolution][resolve] preserves all 123 rules at the empty
table. It acts on explicit calls outside isolated thread bodies.
`branches` recovers both typings from an arbitrary typing of the
scheduled term. `peel` uses stoup β and the two projection β laws
to expose the selected handler. `equation_iff` works even for refined
handlers fixed by their own reply. For ordinary heap code, reconstruct
each comparison from resolved outcomes on the owned heap. Combine
them by congruence and undo each rewrite. No witness or fresh address
is added to the data context of the conclusion.

**Several queries.** Build [`Observable`][trees] from identical
subtrees, pairs of heap leaves as above, ordinary rewrites and binary
queries. At each query check `Separated` on the conclusion’s inputs.
For either bit b, the left program’s branch b and the right program’s
opposite branch must have disjoint sets of events. An event is a
nominal return with its final heap or possible divergence. Partial
typings provide fault freedom. Exit tags are one way to prove disjointness.

[`choice_events`][events] proves that either branch runs with the
same argument and heap and no newly bound name at the scheduler step.
In [`Separated.split`][proof], equality of the two unions then forces
equality of the matching branches. Recur down the tree. At the larger
table [semantic typing reconstructs both partial typings][fits] for
nonallocating endpoints. The [proof][tables] derives the equation at
the empty table and lifts it back. This allows the given comparisons,
including intermediate cuts, to use the heap schemas.

## How two calls can exchange roles

Use [`Exchange`][exchange] at one arrow when both lambdas begin
with two `.ch .unit` instructions. Each continuation is ordinary
loop-free code using only read, write and free. On each admitted
owned heap, [`Counts`][count] asks that whenever the two
continuations share a nominal result, their reply pairs have the
same number of true bits. The result includes the final heap.
Check this at the union or hidden domain. There is no requirement
that the two mixed pairs have distinct results.

1. [Invert the two scheduler steps][queries] to get semantic typings
   of the continuations. [Completeness on existing cells][existing]
   supplies total deterministic typings at identity exits. Each
   continuation has just one nominal return for each reply pair.
2. [Match the four pairs][matching]. Agreement of the whole programs
   identifies their sets of returns. The count distinguishes each
   constant pair. Among the two mixed pairs, draw an edge for each
   common return. Every row and column has a neighbor. For a two by
   two graph this gives either both direct edges or both crossed edges.
3. [Derive the equation][glue]. The sets of inputs agreeing in each
   order are equivariant assertions. Compare continuations on each
   set by typed heap completeness. Use action congruence twice and
   the typed commutation schema on the crossed set. Region disjunction
   joins the two proofs under the argument binder. No runtime test
   of the heap or weakening of the supplied label equations is needed.

`Exchange.region_iff` and `.label_iff` characterize derivability
by framed semantic validity under these hypotheses. If a matching
is already known for each input, `Exchange.glue` needs the two
semantic tail typings and drops the count condition.

## Unrelated cuts on unrooted inputs

The [one-cell client][cells] uses exactly the [unrooted 0/1 domains][basis].
Opposite projections and tag senders reach a common router. One reply
forwards the argument. The other allocates through a loop on one side
and directly on the other. `sample` exhibits two distinct nominal
returns at either endpoint, with the cell at 9 and the argument 6.

`joined` uses two transitivity proofs through different ghost guards.
`no_reuse` excludes either middle label on the union for every mode,
grade and exit refinement of that shape. `tags_differ` rules out
agreement of the two senders. `hide` allows a cut depending on the
key, and `needs_key` changes just that witness. This proof
does not need the seven exclusions of [handler chains][chains].
`with_heap` lifts this particular empty-table derivation.

## What remains open

* [`Limits.both` and `.reject`][limits] show that two uniform tests can
  miss a mixed reply even without heap actions. Unresolved outcomes
  alone can also miss [a complemented reply][resolve].
* [`Limits.no_ordered_test`][limits] rules out fixing distinct replies
  by position at the larger table. The [commutation proof][swap]
  equates returning the first bit and returning the second. Either
  mixed assignment breaks agreement, even on the empty heap.
* At the empty table `Limits.opening` and `.tests` give a scheduled
  ghost equation that loses derivability on adding an unused address.
  Semantics still validates it and both uniform resolutions.
  [Allocation congruence][allocation] changes the underlying example
  at the larger table.

These examples refute proof methods. None supplies two derivable
record premises with an underivable conclusion. General refined
endpoints and arbitrary unobserved choices still lack a proof.
Already for three queries, the one-true class has three histories.
Lists of returns such as `[a, a, b]` and `[a, b, b]` have the same
set but different multiplicities when `a ≠ b`. No permutation
matches them. This combinatorial obstruction only concerns the
matching argument. It leaves open what the two *derivations*
force beyond equality of outcome sets.

## Check locally

```sh
p=Silmaril.SSA.SchedulerRecords
modules="Thms Observable.Thms History.Thms Examples.Thms Limits.Thms Exchange.Thms Exchange.Cells.Thms"
targets=""
for m in $modules; do targets="$targets +$p.$m"; done
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/scheduler-records/Client.lean
for m in $modules; do
  lake env leanchecker --fresh "$p.$m" || exit 1
done
node tests/ssa/krishnaswami/check_docs.cjs
```

The [named client][client] permits two unrelated cuts or a witness-dependent cut. Neel Krishnaswami
wrote the calculus, soundness proofs and proposed rules. See
`lean/SSA/Ref/{Sound,Assn}.lean` at
[`80df7eaef18731316a51ccf036a32b6eb662b033`][notice].
The scheduler decompositions, record proofs and examples here are
independent Silmaril contributions under [MIT][license].

[question]: ../current.md#remaining-proof-questions
[pin]: ../../../../NOTICES/KrishnaswamiSSA/README.md#the-current-model
[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md#original-import
[license]: ../../../../LICENSE
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[semantic]: ../../../../Silmaril/SSA/RuleCorrespondence/Labels.lean
[specs]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[table]: ../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[history]: ../../../../Silmaril/SSA/SchedulerRecords/History/Defs.lean
[packet]: ../../../../Silmaril/SSA/SchedulerRecords/History/Thms.lean
[defs]: ../../../../Silmaril/SSA/SchedulerRecords/Defs.lean
[api]: ../../../../Silmaril/SSA/SchedulerRecords/Thms.lean
[trees]: ../../../../Silmaril/SSA/SchedulerRecords/Observable/Defs.lean
[observable]: ../../../../Silmaril/SSA/SchedulerRecords/Observable/Thms.lean
[events]: ../../../../Silmaril/Proofs/SSA/SchedulerRecords/Events.lean
[proof]: ../../../../Silmaril/Proofs/SSA/SchedulerRecords/Observable.lean
[tables]: ../../../../Silmaril/Proofs/SSA/SchedulerRecords/Semantic.lean
[runs]: ../../../../Silmaril/SSA/ReturningRecords/Defs.lean
[resolve]: ../../../../Silmaril/SSA/ReturningRecords/Scheduler/Thms.lean
[fits]: ../../../../Silmaril/SSA/WitnessCuts/Clients/Thms.lean
[cells]: ../../../../Silmaril/SSA/SchedulerRecords/Examples/Thms.lean
[basis]: ../../../../Silmaril/SSA/RecordBasis/Example/Defs.lean
[chains]: handler-chains.md
[limits]: ../../../../Silmaril/SSA/SchedulerRecords/Limits/Thms.lean
[swap]: ../../../../Silmaril/Proofs/SSA/SchedulerRecords/Swap.lean
[allocation]: allocation-congruence.md
[client]: ../../../../tests/ssa/scheduler-records/Client.lean
[exchange]: ../../../../Silmaril/SSA/SchedulerRecords/Exchange/Thms.lean
[count]: ../../../../Silmaril/SSA/SchedulerRecords/Exchange/Defs.lean
[exchange-cells]: ../../../../Silmaril/SSA/SchedulerRecords/Exchange/Cells/Defs.lean
[exchange-client]: ../../../../Silmaril/SSA/SchedulerRecords/Exchange/Cells/Thms.lean
[queries]: ../../../../Silmaril/Proofs/SSA/SchedulerRecords/Queries.lean
[existing]: ../../../../Silmaril/SSA/TypedCompleteness/Existing/Thms.lean
[matching]: ../../../../Silmaril/Proofs/SSA/SchedulerRecords/Matching.lean
[glue]: ../../../../Silmaril/Proofs/SSA/SchedulerRecords/Exchange.lean
