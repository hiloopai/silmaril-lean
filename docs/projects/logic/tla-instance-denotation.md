# First-order TLA+ INSTANCE denotation

Import `Silmaril.Logic.Temporal.TLA.DataElab.Instances.Defs`. First call
`Resolution.Instances.check registry root externalLevels`. Pass the resulting
`CheckedInstances` value to a selector along with the semantic external
signature, an expansion depth bound, and the selected definition's
`BindingId`. Each selector uses the level certificate paired with the
resolved registry. A `BindingId` is specific to its graph.

Select a nullary source definition, such as `Out == I!Member`. State
selection admits constant and state levels, and action selection admits
action level. `DataElab.Instances.lowerState` and `lowerAction` select the core
fragment. `lowerCollectionState` and `lowerCollectionAction` add the collection
profile for both home bodies and host expressions, including WITH replacements
and actual arguments. Use `CheckedExpr.eval` with a single valuation or
`Collections.CheckedAction.eval` with rigid, source and target valuations.
Both collection evaluators take `CollectionOperations`, including the tagged
adapter. A source definition can call generated members from named and
anonymous instances, including nested frames. [Replay API](../../../Silmaril/Logic/Temporal/TLA/DataElab/Instances/Defs.lean) ·
[Instance resolution and level checking](tla-module-instantiation.md) ·
[Endpoint evaluation](tla-data-elab.md#checked-source-and-target-evaluation) ·
[Collection profile](tla-data-elab.md#state-level-collection-expressions)

## Substitution and endpoints

Qualified arguments keep their resolver paths at each segment. Expansion
binds the namespace arguments first and passes the remaining arguments to the
member's home declaration. When the home is another generated member, replay
continues in the enclosing instance's frame.

Each expression replacement is expanded in the incoming host frame with the
namespace's formals. An operator replacement captures its resolved binding and
that host frame. When the home body applies the replaced operator, the arguments
are expanded in the home frame and the captured operator is invoked in its
host frame. The new frame is installed after preparing every replacement.
This preserves simultaneous WITH when the host and instancee share
declaration IDs. Source bodies and their LOCAL helpers resolve references
at their original home sites.

Expression actuals and replacements are expanded terms. A prime on the host call
or in a home definition shifts flexible reads in the substituted operand to
the target endpoint. Rigid assignments and enclosing witness values retain
their scope. Bounds and bodies inside a primed operand use the target. A
prime whose expanded operand reads `@` from an enclosing EXCEPT reports
`primeCrossesOldValue`, including when a WITH replacement introduces the read.
[Lamport, *Specifying Systems*, §17.8](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=352)

A nullary LET instance binds its members in the lowering context of the LET
body. Each member call replays the plan with the LET declaration's lexical
context and the enclosing instance frame as its host. A replacement such as
`c <- x` therefore denotes the caller's `x`, even when the home body binds its
own `x` around the use of `c`. Temporal formula lowering reaches LET instances
only inside data expressions. A temporal-level LET still reports
`unsupportedFormula`.
[LET INSTANCE scope](tla-module-instantiation.md#nullary-let-instance)

Unsupported syntax and expansion exhaustion report source sites. An expanded
term needs a mathematical value interpretation, including the caller's
ID-keyed external primitives. Direct selection of a generated member,
general operator-valued WITH, recursion, theorem substitution and source
proof verification remain outside this profile.

## Temporal formulas

`DataElab.Temporal.lowerFormula` and `lowerAction` check the resolved registry
and follow module-level INSTANCE calls from a nullary source definition. Replay takes
data expressions as instance and operator actuals. It uses the level
annotations for the current instance path, with parameter levels supplied
by the caller. Each WITH replacement uses its captured host frame.

An existential `\EE` in a home definition introduces a lexical flexible
coordinate. Substituted reads retain the coordinate they had in the caller,
including reads under prime and same-spelled binders from different modules.
The resulting formula uses the existing stutter-equivalent projection
semantics. Flexible universal quantification replays the same way only with the
`universalReplay` opt-in ([`\AA` under INSTANCE](tla-data-temporal.md#aa-under-instance)). A direct ENABLED replays only with the `enabledReplay` opt-in
([ENABLED under INSTANCE](tla-data-temporal.md#enabled-under-instance)). WF replays
only with the `weakFairReplay` opt-in
([WF under INSTANCE](tla-data-temporal.md#wf-under-instance)), and SF only with
`strongFairReplay` ([SF under INSTANCE](tla-data-temporal.md#sf-under-instance)). Modal arguments and LET expansion of modal
operators also remain outside the temporal selector.
[Temporal quantifiers](tla-data-temporal.md) ·
[Level replay profile](tla-module-instantiation.md#scope-and-checks)

The pinned `MemoryHost.LM!Spec` lowers the original `InternalMemory.ISpec`,
including initialization and the bracketed next action under all three
hidden coordinates. The kernel checks a behavior equation for the `IInit`
slice and a membership equation for the original `MemoryInterface.MReq`.
It also checks tagged action equations for `Req`, `Do`, `Rsp` and their
`INext` disjunction. The action comes from the full host lowering, where
the simultaneous INSTANCE substitutions bind `mem`, `ctl` and `buf` to
`Memory.Spec`'s hidden coordinates and forward the captured `Send` and
`Reply`. The `INext` equation takes set-valued `Proc`, `Adr` and `Val` and
Boolean-valued interface operators as premises. The equations use tagged
application, update and choice policies on arbitrary endpoint assignments.

The square bracket adds equality of the resolved tuple
`<<memInt, mem, ctl, buf>>` to the `INext` disjunction. The full behavior
equation characterizes satisfaction by a witness initialized at time zero and
taking a bracketed step at every index. The three original flexible binders use
temporal hiding. Equivalently, the witness's `memInt` trace and the input's
`memInt` trace have a common stuttering expansion. The reverse direction lifts
that expansion back to the input's visible valuation.

At unit 8 of the unmodified, hash-pinned `InternalMemory` source, the gate
lowers the entire `ISpec => []TypeInvariant` statement. The kernel checks
that the antecedent is the same body used for the host equations, with
`mem`, `ctl` and `buf` read at their original declaration IDs. The proof
strengthens `TypeInvariant` by requiring every busy processor's buffer entry
to belong to `MReq`. `IInit` sets every controller to `"rdy"`. `Req` stores a
request from `MReq`, and `Do` and `Rsp` leave the selected processor non-busy.
Graph update preserves the entries for other processors.

In `Do`, the request schema supplies a valid address for a read and a valid
payload for a write. The memory function returns a value in `Val` on each
address in `Adr`. The write response belongs to the buffer range by its
`{NoVal}` summand for every fixed choice policy. The invariant rule combines
initialization, the three action branches and tuple stuttering, then projects
`TypeInvariant` at every index. The theorem uses the same set-valued
`Proc`, `Adr`, `Val` and Boolean `Send` and `Reply` premises as the action
equations, with arbitrary `InitMemInt`, fixed adapter policies and behaviors.
[Pinned theorem statement](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/InternalMemory.tla#L42) ·
[Lean theorem and axiom gate](../../../tests/semantics/tla-temporal-source/InstanceReplay.lean)

Parsed controls check same-spelled binders, a union that reads both the
caller coordinate and a primed captured replacement, and rejection of
universal hiding without its opt-in and of bare actions.
[Pinned boundary](tla-named-functions.md#whole-module-limits) ·
[Behavior and action equations](../../../tests/semantics/tla-temporal-source/InstanceReplay.lean)

## Verification

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.DataElab.Instances.Examples \
  +Silmaril.Logic.Temporal.TLA.DataElab.Instances.CollectionExamples \
  +Silmaril.Logic.Temporal.TLA.DataElab.Collections.Examples \
  +Silmaril.Logic.Temporal.TLA.Resolution.Instances.Examples \
  +Silmaril.Logic.Temporal.TLA.DataElab.Examples
python3 -I tests/semantics/tla-collection-binders/check.py
python3 -I tests/semantics/tla-temporal-source/check.py
python3 -I tests/semantics/tla-let-instance/check.py --sany
scripts/check-layout.sh
```

The parsed fixture expands repeated and nested calls through the production
lowerer. The kernel checks equations for the selected Boolean actions across
arbitrary source and target Boolean valuations. The same nested fixture
selects a state value and an action using a host prime. Further equations
check implicit shared IDs and simultaneous swaps. Guards check argument levels
at each segment, unsupported operator replacements, and the depth bound.
[Core regressions](../../../Silmaril/Logic/Temporal/TLA/DataElab/Instances/Examples.lean)

A second parsed fixture reaches an ordinary definition through both a named
instance and a LOCAL anonymous instance of a theorem-bearing module. The
kernel checks the source and target values for their lowered definitions.
The fixture includes ENABLED in a home theorem and an unproved FALSE
statement. Both stay outside definition replay.
[Theorem and assumption scope](tla-module-instantiation.md#theorem-and-assumption-scope)

The LET INSTANCE fixture instantiates `Read == \A x : c = x`. The kernel
checks that `LET I == INSTANCE Lib WITH c <- x IN I!Read` equals
`\A a : x = a` for the host constant `x` in every value model. It checks the
same equation for a state variable, a second LET instance reading `I!Val`, and
a LET instance in a home body replayed through a module-level instance. It also
checks a primed replacement at the target endpoint and an enclosing rigid
binder `x`, both explicit and through implicit `c <- c`. A same-named binder
around the call does not reach the home body. Over Booleans the results are
false, where a capturing substitution would give true. The staged harness
compares accepted levels and rejections with pinned SANY.
[LET INSTANCE equations](../../../Silmaril/Logic/Temporal/TLA/DataElab/Instances/Examples.lean) ·
[Staged cases](../../../tests/semantics/tla-let-instance/check.py)

A nested operator-valued WITH fixture replaces an inherited operator with a
LOCAL host definition and replaces a shared constant in the same WITH.
The kernel checks the endpoint equation for arbitrary Boolean valuations.
The host operator reads the original constant, and the home body reads the
replacement. A nested implicit forwarding preserves the captured operator
across both frames. The theorem's axiom closure is audited.
[Endpoint equation](../../../Silmaril/Logic/Temporal/TLA/DataElab/Instances/Examples.lean)

The collection fixture checks equations for a named call with a record actual,
an anonymous call building a graph after a simultaneous swap, and two actions.
One primes the whole named call, including a flexible host read whose name
also occurs as a home binder. The other reads the old graph entry at the
source and a substituted variable at the target. Negative cases check the
state selector, a level ceiling at the WITH site, and a prime that crosses an
enclosing `@` binding. The pinned corpus gate also replays the original
`WriteThroughCache.Coherence` body in a projected module through a parsed
host. [Collection regressions](../../../Silmaril/Logic/Temporal/TLA/DataElab/Instances/CollectionExamples.lean) ·
[Corpus gate and scope](tla-data-elab.md#writethroughcache-corpus-gate)
