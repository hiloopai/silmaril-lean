# Driver bags for Lemon control

Start with the client contract, define the abstract bag, then verify a high-level driver
bag against it. A lowering proof or translation validator relates a concrete Lir bag to
that high-level behavior. The existing parser validation connects its canonical Lir
lifecycle to installed assembly. These are proof dependencies. Implementations refine
upward from assembly through Lir and high-level control to the abstract bag. Return
observations travel in that direction. A finite completion guarantee transfers from an
abstract entry to a represented implementation entry only with separate progress evidence.
[Lemon Lir and assembly validation](sqlite-lemon-validation.md)

## Contracts and the high-level driver

`Contract` states the public admission predicate and admissible typed returns, ordered
observations, and final logical states. `AbstractBag` supplies behavior for each
typed request over private state and a shared import world. Its behavior depends
on a supplied environment of import relations. For Lemon, the abstract behavior
can use the lifecycle and control relations in `Grammar`. The reduction, error,
discard, and other action contracts describe the local calls and their resources.
[Driver definitions](../../../Silmaril/Machine/DriverBag/Defs.lean) ·
[Lemon lifecycle](../../../Silmaril/Machine/Lemon/Grammar/Defs.lean) ·
[SQLite action contracts](sqlite-lemon-validation.md#sqlite-action-contracts)

`ProgramBag` binds an exported request and private state to a `Program` term.
The syntax has a return and a typed import call with a continuation indexed by
its reply. It reuses Track A's dependent request signatures. The RVSDG action
script composes a fixed sequence of imports. The driver needs a reply to choose
its next call or return early. The finite term makes that choice explicit and
lets `Program.Runs` concatenate effect batches and thread the actual world
between calls. Term continuations are Lean functions. A future lowering must
choose a representable fragment or validate particular Lir bodies.
[Track A signatures](../../../Silmaril/Semantics/TrackA/Interaction/Defs.lean) ·
[RVSDG action scripts](../../../Silmaril/SSA/RVSDG/ActionScript/Defs.lean)

`Program.Safe` requires each reached import's precondition and checks the
continuation for every result, effect batch and post-world allowed by that import.
`Program.Safe.sound` uses any provider satisfying the local contract. It proves
`Program.Total` and matches every actual return to a postcondition witness.
The relation between provider state and logical world is carried through each
reply. A total provider must guarantee finite normal completion at that entry.
A model with faults or divergence supplies this guarantee from its own semantics.
An error or stop indicated by a typed reply can be an ordinary completed call.
`Refines.trans` composes representations and `Contract.Correct.of_refines`
transfers correctness to a refining bag with the same typed results and ordered
observations. Both judgments apply at represented entries. Each deployment must
establish the entry representation for the callers it admits.
[Transfer theorems](../../../Silmaril/Machine/DriverBag/Thms.lean)

The regression gives the abstract driver its own two-path relation. A check of
a positive token can stop immediately or pass its post-world to an EOF import,
which returns a typed value and emits the second event. The independent client
contract constrains the response, event order and final world. The negative provider
allows the early return and also allows a check reply whose EOF continuation
cannot progress. Lean proves that this provider admits a finite driver return
and fails `Program.Total`.
[Regression](../../../Silmaril/Machine/DriverBag/Checks.lean)

## Typed action linking and selective inlining

`LinkedImports` keeps linked actions and residual imports in separate request
namespaces and retains their dependent reply types. An `ActionProvider` supplies
the linked interpretation, residual environment, and candidate body for each
action. The group map assigns a stable identity to each typed request. A plan
refers to groups at that fixed provider installation. All occurrences of a
selected group use the typed body for their request, including occurrences
behind reply-dependent continuations.
[Linking and selection definitions](../../../Silmaril/Machine/DriverBag/Inlining/Certified/Defs.lean)

Certification checks every typed request of a selected group against its
linked interpretation. It requires agreement on all complete returns,
including the exact event list, result and post-world, and separate agreement
on `Program.Total`. Splicing runs the provider body over residual imports and
passes each possible reply and its actual post-world to the caller's
continuation. Administrative dispatch is silent in this observation model.
A visible call event must appear in the provider body's observations in the
same order. `Inlines.returns` and `Inlines.total` give equivalence at every
entry. The private return state and all represented world components, including
frames and ownership, are carried through that equivalence. Frame validity and
ownership obligations themselves come from the linked provider's contracts.
`Inlines.refines` connects the result to `Contract.Correct.of_refines`.
[Preservation theorems](../../../Silmaril/Machine/DriverBag/Inlining/Certified/Thms.lean)

`ActionProvider.Plan` is a lattice ordered by inclusion of selected groups.
A selection must consist of certified groups and be closed under the
provider's fixed prerequisites. The meet uses intersection and the join uses
union, with both operations preserving certification and prerequisite closure.
Each such plan determines a bag rewrite through `ActionProvider.Inlines`.
`ActionProvider.inline_sup` proves that two passes at the same installation
produce exactly the bag given by the join. As a result the passes commute and
each pass is idempotent.
The source and plan retain selection provenance even when different plans
produce equal code. For example, a group can be absent from the source, or
the original driver can already contain the same residual code that would be
spliced into another driver. Ordinary inlining has no general inverse on
driver bodies.

The pass traverses the original driver and its continuations once. The inserted
bodies have a residual-only signature. Recursive action expansion, changes
of provider, and observations of divergence or intermediate machine states
are outside this model. An installed Lir implementation still needs its own
`LirValidation` evidence for whichever high-level behavior it implements.

The regression replaces a scan with two ordered effects and leaves a finish
action imported. The scan can take either reply, and the true reply reaches the
finish. The positive case checks the typed result, updated private cursor,
shared counter and caller-owned frame. The blocked finish case still admits
the early return, while progress fails. The regression also excludes a
provider body that would drop a visible event and checks that selecting the
finish requires selecting the scan.
[Inlining regression](../../../Silmaril/Machine/DriverBag/Inlining/Certified/Checks.lean)

## Handoff to Lir and assembly

`LirInterface` assigns typed requests to actual exports and encoded arguments.
The build supplies the memory representation and the interpretation of actual
ordered `Lir.Receipt` values, raw results and endpoint effects. For a particular
installation, `LirValidation` requires coverage of the export and a finite routed
run for each represented total driver call. Every routed return must match a
high-level return, including final-state representation and observation adequacy.
The binding and receipt proof should identify each logical import through its
actual target and preserve the arguments and replies used by control, in order.
`LirValidation.sound` transfers the client guarantee to `Lir.Bag.MethodContract`.
`MethodContract.onlyReturns` then gives normal completion in the underlying
deterministic Lir semantics.
[Driver correspondence](../../../Silmaril/Machine/DriverBag/Lir/Defs.lean) ·
[Lir transfer theorem](../../../Silmaril/Machine/DriverBag/Lir/Thms.lean) ·
[Lir bag theorems](../../../Silmaril/Machine/CBackend/Lir/Bag/Thms.lean)

For SQLite, future work must instantiate the abstract driver against the
tokenizer protocol and parser lifecycle, define concrete high-level control
and establish its import preconditions and continuation invariants for the
SQLite profile. It must then prove the correspondence for an actual installed
Lir bag and reconcile that proof with the canonical parser Lir contract and
the per-build native linking evidence. Local action bodies eventually
discharge the action contracts with their own progress, observation, ownership
and framing proofs.
[Remaining parser-control integration](sqlite-lemon-validation.md#remaining-parser-control-integration)

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.DriverBag.Checks
lake build --wfail +Silmaril.Machine.DriverBag.Inlining.Certified.Checks
make check CHECK_TARGETS='+Silmaril.Machine.DriverBag.Checks +Silmaril.Machine.DriverBag.Inlining.Certified.Checks'
```
