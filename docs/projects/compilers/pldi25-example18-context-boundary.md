# Example 18 contextual boundary and scalar continuations

## Frozen theorem

`prot_mutable_reorder_write_up_activated_paper_ctx` proves
`ctx_ref prot_mutable_reorder_write_up_activated_paper_opt
prot_mutable_reorder_write_up_activated_paper_unopt`, with the optimized
term as target. `ctx_ref` quantifies over a syntactic context `C`, a
function name `fname`, its formal `x`, and a common program `p`. Each
function already in `p` must be well formed and closed under its own
formal, `C` must be well formed, and the union of the two plugged
free-variable sets must be contained in `{x}`. The Tree Borrows
well-formedness predicate includes the value well-formedness check and
excludes literal places. The two whole programs insert
`(x, fill_ctx C e)` at `fname` in `p`.

Whole-program refinement starts both programs in the empty initial state
at `main([poison])`. Under source safety it gives target safety,
target-to-source fair divergence, and a related source main return for
each finite target main return. The result observation relates two
places without exposing their locations, relates value lists pointwise,
and allows any target scalar against source poison.

The proof first establishes the open `log_rel` judgment in `sborGS`.
`gen_log_rel` quantifies over closing maps of related results and
carries thread ownership through the simulation. The proof introduces
related values for the free `f` closure, input pointer and `g` closure.
It uses `sim_call` for both unknown calls and resumes with their related
results. `open_to_closed_call` uses the source lookup, the logical
program relation, the installed programs and the external relation on
call arguments. The closed theorem instantiates `log_rel_adequacy` at
`#[sborΣ]`. That proof lifts through the syntactic context and function
binding and extends the related program using reflexivity for the other
well-formed functions. `prog_rel_adequacy` initializes the state
interpretation and relates poison; generic `slsls_adequacy` derives the
source `main` lookup from safety and extracts the three behaviors.
These are proof resources and constructions. The contextual theorem
exposes the context, closure and program premises above and the source
safety implication in `prog_ref`.

## Lean theorem and the obligation that changed

`Graph.SharedWriters.literal_adequacy` starts from literal `InitCall`
in supplied physical pools. It requires related well-formed states,
an incoming aliased root with a related public byte, owner bounds,
scope and access evidence, and physical source `Finite.Safe`.
Its Lean-only restrictions include the certified CPS plan for `f`,
certified bodies and a source-lookup certificate for `g` and its
helpers, fixed-point memory access permits, private-region separation,
and finite certified fork trees and cyclic store scripts with their
footprint policies. The shared-writer policy allows compatible callee
and cycle stores on public bytes. Ordinary peers still use exact
frames. The result gives target safety, matching finite physical
selections and per-slot returns, and fair-round reblocking on the
growing pools. `Observes` compares empty return values and adds
`PostExit` for slot zero. The proof works with live peers after the
caller returns. [Lean statement](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/CPS/Growing/Graph/SharedWriters/Thms.lean)

Before this extension the active callee certificate could sequence
an anonymous let or use the fixed identity continuation of
`Graph.Body.bind`. `Graph.Body.letResult` accepts named continuations
over the existing expression syntax. Its premises are a related
right-hand side, syntax certificates for both open templates, and a
body certificate after substituting any pair of related singleton
scalars. `Graph.prim` lifts a real RHS step under each let frame
with the same access effect. At a result, the real bind steps use
`Expr.bindResult` to enter the certified residuals without changing
either shared state. Substitution uses lexical shadowing. The syntax
certificate supplies the source no-fork replay and the post-entry
code classification even before the bound value is known. Both bind
steps consume a physical selection, so the existing rank and fair
reblocking continue to apply.

`Graph.bind_captured_stores` derives the continuation premise for any
finite chain of permitted stores using the captured value. The proof
specializes the template and certifies its residual by induction over
the sites. The physical client `literal_captured_stores` instantiates
the disjoint growing-pool specialization at literal aliased entry.
After a peer fork, the cycle writes `41`. The callee reads and binds
it, shadowing its formal parameter, and the cycle then changes the
input to `20`. Two actual stores use the captured `41`, and the
residual callee returns `41`. Finite adequacy supplies the matching
source selections under physical source safety.
[Binding statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/CPS/Growing/Graph/Thms.lean)
[Physical client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

## Open evaluation-context compatibility

`OpenCall.Context.Open` quantifies over every finite paired environment
that supplies related closed results for the union of free names, every
index, and every pair of states satisfying the chosen world. It uses the
existing expression syntax and single-result substitution. List
substitution implements simultaneous substitution of closed results.
`close_let` masks the binder in the body only. `related_install` and
`close_install` relate the extended environments and identify the exact
residual produced by the runtime bind. These implement the substitution
seams at `parallel_subst.v:59–74,111–145` and
`gen_log_rel.v:130–167`.

The runtime relation is indexed by a target-step budget and an explicit
stutter rank. A positive budget exposes either a target result with
finite source completion, or physical target progress and a finite
source trace for every target primitive step. An empty source trace
requires a strictly lower successor rank. One initial rank works at
every budget for a given closing environment and state pair. The world
holds at matched boundaries, including at budget zero and after source
completion. `OpenFrom` allows an incoming world specialized to the
closing environment and starting phase. Its uniform specialization is
`Open`.

`OpenCall.PublicRun` certifies a chosen terminating pair of executions.
`Callee.ProgramRel` supplies certified program bodies for its own
grammar, and the growing scheduler relates already-instantiated caller
phases. The open rule reuses the runtime and frame vocabulary and
supplies per-step matching. Its premises contain no matched execution
traces.

`open_fill` composes arbitrary finite lists of paired evaluation frames
with an `OpenFrameRule` for each pair. A frame supplies its free-name
coverage, commutation with closing substitution, and a local resumption
rule at paired values or places. The physical theorem `closed_frame_at`
derives the running-hole case from `Scheduled.focus_unique` and lifts
each step of the source trace through the source frame with the same
length. Empty matches pass the original strict rank inequality through
the frame. At a target result, it runs the finite source completion
under the frame before executing the source frame's own resumption.
`Scheduled.primitive_unique` covers all actual target successors on
resumption.
The target resumption certificate currently uses the `Allocation.Head`
branch of the combined runtime. The let instance proves `LetPS` from
a related RHS and an independently open-related body. The call-argument
instance proves `CallPS` from literal function-name lookups and a
certificate on the installed bodies at arbitrary related arguments.

The fixture closes a free call argument to `41` and `40`, with old
assignments `7` and `6` to the let name. It composes a real call frame
and let frame, then matches dispatch and two shadowing binds. Its
physical source steps and return follow from the simulation. The
initial world is Example 18's `FramedState` in the Reserved phase.
The conclusion retains the logical payload and runtime protector
through that same invariant. [Compatibility statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Thms.lean)
[Physical fixture](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Checks.lean)

## Physical non-lockstep suffix

`open_cleanup` applies the open relation to the exact post-`g` syntax
with free names `x` and `c`. The related closing environment supplies the
caller cell and call ID. The incoming physical hypothesis is
`PhaseScheduler.Active`, including the related state, runtime
protector, protected scalar, local cleanup and target zero. The
scheduler's cleanup progress and match theorems supply the actual
local steps. The adapter converts their `Activation.Step` traces to
`Source.Steps` of the combined no-fork runtime. It carries
`CleanupPhase` across every match, reusing the scheduler's
`Callee.rank` bound. This retains the Active ownership, the published
empty payload with a live protector, and the erased token and public
byte at the corresponding phases. The world projects away residual
syntax for use by the enclosing continuation.

The first target free matches five physical source reductions. The
source copies and dereferences the local pointer, stores zero through
the protected tag, discards the store result, and frees the local
cell. The residuals match the free's let, the call exit and the final
let. The fixture checks an actual first selection under a named let
after closing the open suffix. `cleanup_first_in_frame` supplies the
five source steps under that very frame and relates the resumed pair
at every budget. Separate checks exercise source completion underneath
a let and a target-only administrative let whose `Callee.rank` drops
from one to zero.
[Open suffix statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Suffix/Thms.lean)
[Physical suffix fixture](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Suffix/Checks.lean)

## Source-indexed lookup and ownership resumption

In the frozen model, `CallPS` dispatches the installed function without
a memory effect or spawned threads. `func_rel` supplies a simulation
of the applied bodies for every pair in `ext_rel`, and `prog_rel` is
indexed by the source table. Tree Borrows uses `rrel` as the external
result relation. `sim_call` records a logical call and a continuation
that consumes related results. During `open_to_closed`, reachable
source safety reveals the source lookup. The program relation gives
the target lookup, the pure dispatch transports the state
interpretation, and the body simulation binds into the continuation.

`LookupRel` is the local Lean premise for that program lookup. It
requires the actual source lookup to select a target lookup and
ranked body evidence for every related argument pair in its
argument-indexed world. `installed_of_source_call` recovers the lookup,
substituted body and unchanged state from a combined physical source
step. `lookup_call_of_source_ready` consumes reducibility at the literal
source call. `lookup_call` constructs both physical dispatch steps
and inverts every actual target alternative. Dispatch takes one
source step, so the body may start with its own rank. `resume_lookup`
keeps the callee world through source-only work at return. The physical
let passes that world's evidence and the related results to the
continuation, which may use a wider world and a different observation
relation.

The certified instance derives the lookup premise from the existing
`Callee.Body` grammar. The related arguments authorize a footprint
contained in the caller's admitted public places. `Callee.body_match_ranked`
checks the actual post-entry head reduction and returns both the
successor frame and the caller preservation certificate.
`CallOwnership` composes these certificates against the original
entry heaps. It keeps the Active protector, exact private bytes and
allocation domains, and the protected scalar and cleanup premises
needed at return. `open_g_cleanup` uses the returned Active evidence
and the retained closing assignments to enter `open_cleanup`.
The checked client installs distinct target and source bodies at
`g`. The written scalars `7` and `9` satisfy the supplied scalar
relation, and the store place comes from the actual closure argument.
The asymmetric administrative lets use the existing decreasing body
rank and finite source completion.
[Lookup and resumption statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Call/Thms.lean)
[Certified client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Call/Checks.lean)

## Whole open expression under certified tables

`Whole.open_example18` relates the full frozen expression from literal
`InitCall` through both calls and cleanup. It closes `i`,
`f_closure_arg`, and `g_closure_arg` from the paired environment.
`close_expression` proves equality to the existing executable
`Entry.Allocation.entryExpr` on each side. The distinct local names
`c`, `x`, and `p` remain bound even when the closing environment
contains assignments to them. The incoming pointer denotes the same
one-root allocation on both sides. The closure arguments can differ
according to the supplied result relation.

`Whole.Tables` supplies the source-indexed `Callee.ProgramRel` and
actual source entries for `f` and `g`. The initial physical premises
are paired well-formed heaps, the public referent, owner bounds, and
permits for the admitted writes outside its block. The allocator
derives the fresh block, caller cell, and Reserved retag. The twelve-step
entry is the checked `init_allocate_retag` reduction. The trace adapter
lifts each actual allocation-fragment step and uses
`Scheduled.primitive_unique` to invert alternatives at that position.

`caller_tail` composes two instances of `resume_lookup`. The first
uses the Reserved world. The ranked body adapter transports the
activation site through each permitted physical effect. The returned
Reserved evidence supplies the real local copy, dereference, paired
writes of target zero and source ten, and result discard.
`activation_runs` derives Active ownership and the disjoint public
write permits. The adapter checks dereference using physical focus
uniqueness and reuses the scheduled primitive uniqueness proof for
copy, write, and bind. The second call uses `CallOwnership` with the
fresh Active heaps as its snapshot. It preserves the private bytes,
the protector and the protected scalar for the checked
`cleanup_at` continuation underlying `open_cleanup`.

The surrounding world records the concrete model selected by entry.
At the two calls it comes from the current Reserved or Active
ownership. The running entry and activation stages are justified by
the remaining checked prefix to their owned endpoint. During cleanup
the existing phase world carries the published payload and the
erased call. The theorem derives the prefixes and local rank matches
from the physical rules and call contracts.

The closed supplied-heap harness exercises different installed bodies
at both `f` and `g`. The source completes an administrative let
before `f` resumes, and the target takes a ranked unmatched let in
`g`. The closing map supplies operands and includes shadowed
assignments to all three internal names. `closed_terminates` obtains
an actual finite target return from the existing certified execution.
`finite_returns` threads the physical source traces dictated by the
whole open relation and derives the corresponding empty source
return. [Whole-expression statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/Thms.lean)
[Closed harness](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/Checks.lean)

## Certified program from empty main

The frozen program observation starts with `Call main [poison]` and
`mkState ∅ ∅ {[0]} 0 1`. Runtime call zero is live even though
`sbor_init` starts with empty logical owner, tag and heap maps.
`prog_rel_adequacy` installs the Iris program resources and relates
the poison arguments. `slsls_adequacy` uses safe source reachability
to resolve `main`, then closes the logical call and extracts safety,
finite return observations and fair divergence. The contextual
entry additionally inserts the expression into any well-formed
closing context and derives a program relation for the other
well-formed functions.

The fixed Lean programs install distinct `main`, `f`, and `g`
bodies in their actual tables. Each singleton pool starts from
`Sparse.empty` at the literal call of `main` on poison. The
eight-step bootstrap dispatches the installed `main`, allocates a
fresh one-scalar referent and initializes it to `5`, binds the
resulting place, takes its address using `RefPS`, and binds the
pointer as the incoming operand of Example 18. The address comes
from the tag and location generated by allocation. The proof
derives the public byte, rooted trees, well-formedness, and
`Whole.Initial` for the resulting state. The empty logical
owner map is separate from the live runtime call set.

`Whole.CallTables` scopes the existing substituted-body contract
to the two names the expression calls. This permits `main` to
use allocation outside the `Callee.Body` grammar while the
`f` and `g` proofs refer to the very same installed tables.
The concrete contracts are proved for all equal argument results.
Both bodies are pure, with an extra source let in `f` and an
extra target let in `g`. `main_match` composes the bootstrap
with `open_example18_at` under its related closing map.

`EmptyMain.target_safe` follows by inverting each actual
singleton-pool step and retaining one unit of target budget
to obtain progress at the final running slot.
`EmptyMain.match_return` quantifies over every finite target
schedule and returns an actual source schedule observing the
same result at slot zero. Both statements hold without an
additional source safety premise for this certified pair. The
checked client exhibits both empty-main programs returning unit.
It reuses the checked terminating target caller and transports the
trace through the extension of the helper table with `main`.
[Empty-main statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/EmptyMain/Thms.lean)
[Physical return client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/EmptyMain/Checks.lean)

## Certified installed contexts from empty main

The frozen Example 18 corollary quantifies over a single syntactic
context, an insertion name and parameter, and a surrounding program.
It requires the surrounding bodies and context to be well formed, and
the filled terms to have no free names outside the parameter. The
program theorem compares the two resulting tables from empty main
under source safety. In `open_to_closed`, the open call case uses
safety at the actual source continuation to obtain its lookup, then
instantiates the source-indexed `prog_rel` under the installed table
resources and related arguments. Target call inversion yields the
actual resolved body. After source dispatch, the body simulation
returns to the logical continuation under the state interpretation.
`open_to_closed_call` is the top-level specialization that takes
source lookup as a premise. `log_rel_adequacy` derives `prog_rel` for
the arbitrary surrounding functions by reflexivity plus insertion of
the context-filled expression.

`Certified.adequacy_with` takes actual installed tables and
`Whole.LocalCalls` at the model chosen by the existing fresh allocator.
The contract for `f` preserves the Reserved world and activation
site, and the contract for `g` works under the Active world with a
snapshot of the private heaplets and protected byte. They quantify over
the actual installed lookup and related arguments to that callee. The
contract premises cover the two local call boundaries. The allocation
prefix, caller between the calls, scope close, and scheduler projection
are derived. The seven-step allocation and reference prefix is
independent of the table and establishes the same `Whole.Initial`
from physical empty memory. The lookup of `main` on poison must expose
the allocated caller under the supplied closing frames. The theorem
inverts that real dispatch and matches every finite physical schedule
from the singleton pool. It derives target progress and matches its
slot-zero returns with equal source results.

`Certified.adequacy` derives the `LocalCalls` premises for arbitrary
tables whose installed `f` and `g` have finite `PurePlan` certificates.
Each nested call certifies the actually installed entries and their
bodies after parameter substitution. Each let continuation is checked
for all related values. The induction gives `Closed` in any incoming
world because these physical steps preserve each state's heap, trees
and call set. Additional source lets prepend actual source work.
Additional target lets consume a unit of rank if the source takes
zero steps. The wrapper class is any finite stack of let-RHS or
installed-call argument frames with certified pure resumptions. The
existing frame rule plugs the actual caller steps under those frames.
The checked instance is parameterized by both ambient tables. It
runs the nested `f → helper → leaf` calls and the postlude let and
`observe` call from literal empty main, and observes integer `42`
on both sides.
[Certified statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/Certified/Thms.lean)
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/Certified/Checks.lean)

The empty entry still uses the same one-root referent, seed and equal
closure arguments. The certified pure class has finite nested call
derivations, and the wrappers act on the result of a single hole.
For the frozen theorem the missing interface is a derivation of the
argument-indexed local ownership contracts from the logical
interpretation of arbitrary well-formed installed bodies, along with
compatibility for arbitrary well-formed closing contexts. General
source-safety lookup and coherent infinite matching would then be
needed at the whole-program boundary. The current scheduler result
covers finite safety and returns with equality on the existing
singleton, no-fork runtime.

## Coherent physical streams and singleton fairness

The frozen `csim_expr_inner` is interpreted under the actual source
pool lookup, continuation, and reachable pool safety. Its observation
branch permits finite source-only steps and requires the postcondition
at the resulting state. Its running branch quantifies over every
physical target primitive. A target-only step goes through
`closed_least_def` and has no spawned threads. A positive source
match takes finite source preparation and then a real source step,
returning to `closed_greatest_def`. The frozen match can also relate
the appended threads. `msim_return` completes source threads whose
target peers have returned and recovers the external result
relation. `msim_fair_divergence` uses source pool safety, the
derived target pool safety, and the fair-run delay construction.
The final `prog_ref` exposes a main-result observation and weakly
fair divergence from safe source runs.

`MatchAt` decreases the target budget. In `AtAll` the initial rank
is shared, but the source length, successor expression and state,
and successor rank for an actual step can be chosen separately for
each budget. The uniform obligation places one tuple of these
witnesses before the universal quantifier over residual budgets.
`Coherent.of_uniform` uses exactly that obligation to close the
all-budgets relation under actual successors. The generic
`Coherent.Simulation` also accepts a smaller independently proved
successor-closed invariant. Its natural-number rank supplies the
well-founded stutter branch. The proof derives every finite
`MatchAt` budget from that invariant. The full all-budgets relation would still need a proof of
uniform closure. The certified interface below uses its physical
phase invariants directly.

`Coherent.match_stream` follows a supplied infinite physical
target stream of positive finite chunks. At each boundary it extends
the chosen source endpoint and rank using the same invariant. It
produces a single source chain with the exact primitive trace for
each target chunk and with a strict rank decrease for each empty
source match. At the physical scheduler boundary, the projection
recovers the exact slot-zero selections and endpoint pools of each
supplied singleton round. Reblocking skips only zero-length source
chunks. They preserve the source expression and state, and a
decreasing natural rank bounds the search for the next positive
chunk. The theorem retains the original target boundary indices
and exactly replays each retained source chunk. Every nonempty
source round selects slot zero, the only possibly active slot.
Thus fairness needs no extra interference or coverage premise in
this singleton case. `Coherent.singleton_adequacy` combines the
fair simulation with the existing finite return and safety
projection. The local simulation includes progress and matching
directly, so the singleton consequence needs no additional source
safety hypothesis.

The checked instance starts with an allocated one-scalar public
root passed as an actual place argument. The installed functions
`g` and `h` forward the argument to each other and alternate
physical stores of `6` and `5`. The additional target let after
`g` dispatch advances with zero source steps and decreases rank
from `1` to `0`. The invariant is checked against every actual
target selection. The fixture proves fair divergence on both
original physical singleton pools and the repeated public-byte
observations at matching boundaries. This instance begins at the
cyclic call on allocated memory.
[Coherent statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Thms.lean)
[Recursive client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Checks.lean)

## Coherent certified contexts from literal empty main

The coherent entry theorem builds the witness phase by phase. The
actual main dispatch uses the installed lookup on the poison
argument and the checked application into the frame stack.
The allocation driver takes its seven checked steps on each side,
including the reference to the allocated root. The next twelve
checked steps choose the private caller cell, start the call and
retag, producing the Reserved site. The four checked activation
steps produce the Active site for the actual `g` call. At each
prefix position, the target primitive is inverted against the
known edge and one physical source edge is consumed. The suffix
of the prefix and the continuation are independent of any target
budget.

`Certified.Coherent.LocalCalls` gives the source-indexed actual
lookup and a successor-closed witness for the applied bodies at
their related arguments. At `f` the witness carries the Reserved
site. At `g` it carries `CallOwnership` with the Active protector
and the entry snapshot of the private heaplets and protected byte.
On return, the frame rule passes the ownership recovered after
the actual source completion to the continuation. For a running
hole, it inverts the selected step under the frame, lifts the
matched source trace under the source frame, and retains the
witness and rank. At a return, the physical let or call dispatch
supplies a positive source step so the next continuation can use
its own rank.

The checked cleanup phase already supplies budget-independent
progress and matching of each selected primitive. Its coherent
adapter uses the same `cleanup_match` trace, rank and next phase as
the finite proof, retaining publication and call removal through
the unit observation. The finite cleanup theorem now uses the
same adapter. The wrapper proof composes these frame rules for the
existing let-RHS and installed-call argument frames.

The finite `PurePlan` class derives the local coherent contracts
by induction. A source-only let is prepended to the physical source
trace, a target-only let spends one unit of rank, and each nested
installed dispatch takes one paired step. The older
`Callee.Body` certificates also give pure plans on the empty-main
footprint, which provides no external write permits.
`Certified.Coherent.adequacy` therefore accepts the original
certified pure interface and packages target safety, matched
finite returns, and conditional fair-divergence transfer on the
original singleton pools. The existing nested-call and wrapper
client uses this theorem to match its physical return of `42`.

`Certified.Coherent.adequacy_with` also accepts local invariants
for bodies that diverge. The checked `g` instance repeatedly
dispatches the installed entry at a literal argument and keeps
the Active ownership world across each paired physical step.
A 27-step target round from literal empty main reaches this loop
after activation. Repeated slot-zero selections give a fair
infinite target run, and the coherent whole-program theorem gives
a fair infinite source run from its own empty main.

The general bounded `Certified.CallsAtEntry` contract still needs
a local successor-closure argument for each body before it can
supply `Certified.Coherent.CallsAtEntry`. The current runtime
result is for singleton no-fork pools, the original allocated
root and arguments, and the existing certified wrapper class.
[Whole-program statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/Certified/Coherent/Thms.lean)
[Literal recursive client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Whole/Certified/Coherent/Checks.lean)

## Coherent witnesses in fixed physical pools

The frozen `csim_expr_inner` quantifies over both physical states,
both installed tables, the actual source pool and the source
evaluation context at slot `π`. It uses the state interpretation,
that slot's lookup, and reachable source pool safety. The
observation branch permits finite source-only completion. The
running branch quantifies over every selected target primitive.
An empty source match stays in the least fixpoint, with an empty
target fork list. A positive match returns to the greatest
fixpoint and can relate newly appended slots. The pool return
theorem observes returned threads after finishing their source
peers, and `prog_ref` exposes the main result under the external
observation relation.

The existing MultiLoop and Relational proofs supply physical
selected-slot matches for specialized caller, cyclic, ordinary
and birth phases. Relational cyclic frames retain scalar-related
bytes and stable store permits, and other peers retain their exact
frames. Their growing-pool fairness theorem reblocks coherent
physical rounds by eventual selection of each active source slot
using target round coverage and the relevant physical syntax rank.
For an arbitrary coherent witness, a slot rank may depend on both
states or the witness selected at the last match. The fixed-pool
scheduler now carries that rank vector with the physical pool
relation. The original local scheduler specializes this interface
with its old syntax ranks and transports reachable source safety
in the relation.

`Coherent.Pool.Component` exposes the effect of a chosen physical
match and of source-only completion. The local compatibility
requirement transports another slot's expression relation at its
same rank and also transports the world of an already completed
pair. `Coherent.Pool.selected` inverts the selected physical step,
replays the component's exact source trace at the same index, and
uses that compatibility to preserve the unselected slots. An
empty source match decreases the selected rank. Finite matching
keeps the rank nonincreasing for each slot omitted by the source,
and strictly decreases it if the target selected that slot.

The fixed scheduler uses these bounds even if other source slots
take steps in the meantime. If an active source slot keeps being
omitted while its target peer is still running, target fairness
selects that peer in each round and the owed slot's rank decreases.
If the target peer has returned, framed source completion supplies
the owed selection. If an entire source interval is empty, the sum
of the valid slot ranks decreases. The same scheduler groups
positive source intervals covering the finitely many active slots.
`Coherent.Pool.adequacy` obtains target safety, any selected finite
return, and fair-divergence transfer from this physical argument.
The coherent component interface proves its closure directly,
so this specialization carries no extra source-safety premise.

The two-slot client starts actual empty main next to a live
installed `spinPeer`. The peer takes real call and let steps on the
target and real call steps on the source. Its administrative let
has an empty source match and rank `1 → 0`. The first target round
selects the peer, main and the peer again before completing the
caller. The peer preserves both complete physical states, so its
steps preserve the caller's ownership. Its own relation depends
only on its code and rank, and survives each caller state update.
The target returns `42` with slot one still live, and the same
physical-pool theorem supplies the matching source observation and
a fair infinite source run.

The fixed-pool theorem accepts other effects when their local
transport obligations are proved. The checked client uses a
state-preserving peer. A memory-writing peer beside the coherent
whole caller still needs a proof that its particular disjoint
updates preserve every caller phase at the existing rank.
Arbitrary spawning contexts additionally require birth alignment
and dynamic active-slot coverage.
[Fixed-pool statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Thms.lean)
[Two-slot client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Checks.lean)

## Remaining obligations

The Graph continuation rule covers singleton scalar results and replay-safe
templates with literal helper operands. The lookup instance here covers
certified public stores, returns and administrative lets. The next
program-closure theorem needs to establish `LookupRel` from a logical
interpretation for surrounding well-formed functions, with arbitrary
related arguments and ownership across their permitted interference.
The checked literal call inversion can consume progress at the source
slot. A contextual theorem also needs to obtain such progress under
reachable source safety for general surrounding programs and contexts.
The certified empty-main theorems use singleton, no-fork pools and
equality of returned results. The growing-pool proofs use supplied
starting states and finite peer certificates.

## Physical cyclic writer during Example 18 cleanup

`Coherent.Pool.Writing.phase_frame` transports the explicit
`PhaseScheduler.Phase` at unchanged thread positions across a paired
public overwrite. It covers the Reserved and Active call worlds,
unfinished activation traces, publication, call exit and return.
The byte must already be allocated on both sides and public in the
incoming view. Its block must be disjoint from the protected referent
and the private pointer cell. The new scalars must be related. The peer
permit checks that the one-byte write leaves the sparse tree exactly
unchanged and that the block's tree is unprotected. This last premise
lets the caller end its call without invalidating the peer's permit.

`Coherent.Pool.Writing.mixed_adequacy` starts at any checked post-`g`
cleanup cursor with one live, installed store loop. The actual dispatch,
overwrite and poison bind each match one physical source step. During
cleanup the caller keeps the peer byte and tree, including across the
source-only zero write, the frees and `EndCall`. The compatibility
proof restores the unselected slot at its existing rank and preserves
the completed world. It feeds the existing fixed-pool scheduler to
derive target safety, equal finite return values and fair divergence
transfer on the original pools. The local certificates supply progress
directly. The client uses actual entry, calls and activation to reach
the certified cursor. It then selects the peer for dispatch, selects the
caller for its free, and selects the peer for a store changing the
public byte from `7` to `23` while the caller still has to end its
call. The caller returns and the peer continues in a fair infinite
run. The same adequacy theorem supplies the source return and fair
continuation.
[Statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Writing/Thms.lean)
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Writing/Checks.lean)

## Literal InitCall with the physical cyclic writer

`Coherent.Pool.Writing.Literal.literal_adequacy` supplies the full
fixed-pool result before either literal `InitCall` is selected. The
entry construction uses related well-formed physical states with a
public incoming referent backed by a singleton root on each side.
It derives the fresh block, the twelve bounded entry reductions and
Reserved ownership from the physical state. Allocator freshness
separates the writer from the new private pointer block. The initial
public byte and separation from the referent keep the writer public
under the extended view and call map. An unselected caller retains
both remaining prefixes and the framed Reserved endpoint across the
actual write. A selected caller inverts its actual entry reduction
and retains the writer's byte and exact tree.

The caller uses `Whole.CallTables` only at the installed `f` and `g`.
`Callee.Installed` resolves each lookup at the supplied related
arguments. Its state-independent syntax certificate covers literal
results, administrative lets on either side, and authorized paired
one-byte stores. `Callee.installed_step_effect` checks each actual
target reduction and a finite physical source match, preserving the
caller frame and the residual certificate until the continuations
resume. The effect is identity or a paired permitted overwrite.
`phase_frame` transports the same residual through the writer's
overwrite using the allocated domains, unchanged sparse trees and
call set, and a related public byte. Callee stores are block-disjoint
from the protected referent and the cyclic writer. The caller effect
therefore retains the exact writer byte and tree at each selection.
Only an unmatched callee selection requires a decrease in the target
syntax rank. The existing fixed-pool compatibility and scheduler
proofs yield target safety, matching return values and fair-divergence
transfer in the actual shared pools. The certificates supply progress
directly.

The client installs two different Example 18 tables with opposite
administrative asymmetries at `f` and `g`. Both actual pools select
InitCall, the writer's dispatch and its store, changing byte `(2, 0)`
from `7` to `23` before allocation and activation. It uses target
safety from the general theorem to select the caller again.
[Statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Writing/Literal/Thms.lean)
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Writing/Literal/Checks.lean)

The fixed-pool theorem uses a singleton incoming root and one
cyclic disjoint writer. It starts with the referent and peer byte
already allocated.

## Rank-preserving coherent births

The frozen `ForkPS` is pure. It returns poison to the selected
thread and emits the unevaluated child expression. The physical
pool rule updates that parent and appends the spawn list in order.
In `csim_expr_inner` the target-only branch requires an empty spawn
list. A positive source match relates newly appended expressions
under the new thread indices and resumes the selected continuations.
The frozen result clause can finish a source thread after its target
has returned. The frozen weak fairness predicate concerns slots that
are eventually always enabled. Its safe-pool characterization groups
steps into nonempty intervals covering the currently active slots.
The Lean `Fork.Fair.Run.Fair` premise uses that round presentation
on the actual growing pools and checks coverage at each round's
starting pool.

The existing `Fork.Family.Spin.Tree` proofs certify finite fork trees,
including both parent and child continuation plans, with explicit
footprint splits and a decreasing outstanding-birth count. Their
physical scheduler uses `physicalRank`, derived from target syntax.
A coherent component can carry its own natural rank.
`Fork.Fair.match_completing_rounds` advances through the actual
target rounds and discharges the finite set of source slots active
at each source boundary. If an owed slot is target-live, target
fairness gives a selection. A matched round that omits this source
slot preserves its exact expression and strictly decreases its
rank. Foreign selections and births leave the rank unchanged in the
coherent adapter. If the target has returned, the selected slot's
local finish gives a positive no-fork source replay. The source
world and other slots are transported through its effect, and the
target boundary stays fixed during this replay. An entirely empty
source match cannot grow the pool and strictly decreases the sum
over its current slots. Each source round covers a nonempty
interval of target rounds. The segment witnesses place source-only
finishes at the target boundaries where their return was observed.
A newborn still active at the next source boundary is owed a
selection there, even if it already took a step in the birth
round. `match_indexed_rounds` specializes the same construction to
the original exact schedule alignment when finishes are disabled.
The existing syntax-ranked clients retain reachable physical
source safety.

The finite fork-tree calculus transfers the residual parent plan and
child plan separately through `Tree.parent_certificate` and
`Tree.child_certificate`. It narrows the relevant footprint at each
birth and charges one birth to its counter, which includes both
subplans. The coherent relation uses the same parent/child split in a
local certificate. `Coherent.Pool.Growing.At.fork` takes the parent's
residual certificate and a child certificate and initial rank for each
still-fresh physical index. Both can certify another fork. The parent
keeps the actual poison-producing sequence after the birth. A
certified discard inverts the physical binding step and takes one
source binding step into a residual certificate with the same states
and rank. Paired discards can precede a fork or a leaf.
`Growing.frame_at` transports the component relation and completed
world at every leaf under an authorized foreign effect. It can apply
this transport to each future child index because that index is
distinct from the selecting slot. `Growing.enlarge_at` narrows the
available indices recursively on physical append. The checked fork
inversion installs the child at the pre-birth length on both sides and
preserves all old ranks, including the parent's. The scheduler charges
births to real matched selections and needs no separate birth counter.
`Growing.selected` matches every actual growing selection, and the
finite result and safety theorems use the original pools. `Growing.finish`
replays the coherent component's certified source-only suffix at
the actual selected index. It records the resulting observation
and transports every other slot and deferred child certificate
at its original rank. `Growing.match_rounds` uses the completing
scheduler with a trivial source guard because the local
certificates already construct physical replay. It takes an
actual fair target run and derives source fairness without a
synchronous-return premise. The checked asynchronous client uses
the installed recursive loop with a real target-only administrative
step. A paired fork appends slot two as a target result and a live
source child. No subsequent target round selects slot two. The
derived fair source execution selects that child in its first
round from the birth boundary and returns `47` there. The
infinite fair transfer also starts before the fork.
[Delayed return client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Checks.lean)

`Growing.Literal.literal_adequacy` lifts the literal Example 18 caller
and its disjoint cyclic writer with an additional memory-free spawning
peer. The parent and child have empty footprints and each discards
poison and returns a certified result. The client checks schedule
`[0, 1, 1, 2, 3, 2]`: the caller opens its call, the cyclic peer
writes `23` over `7`, the spawning peer appends slot three before
activation, and slots three and two return `47` and `31`. The
growing theorem matches the child's observation on the original
source pool. The recursive-certificate client uses the same growing
theorem with the installed recursive peer in slot zero. Slot one
spawns slot two, slot two spawns slot three, and slot one later spawns
slot four. The original slot zero steps after the first two births
and keeps producing actual fair rounds after all three. The target
grandchild is born returned; the finite source observation is produced
by completing its delayed discard and returning `53` at slot three.
[Checked nested and repeated forks](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Checks.lean)

## Source replay before a physical fork

`Growing.replay_and_append` lifts a finite `Scheduled` trace with an
empty spawn list at every primitive step to repeated selections of the
same physical source index. It matches the target fork with one source
fork after that trace. It frames all foreign slots through the actual
source-state effect and transports every deferred child witness in
those slots. The parent and newborn certificates are checked against
the post-replay state. Both children are installed at the common
pre-birth length, and all old ranks stay fixed. `Fork.spawn_singleton`
inverts every nonempty physical spawn label, in any admitted
evaluation context. The scheduled head rules emit the empty list and
the fork head emits exactly its operand; the primitive fill leaves the
label unchanged. The singleton match therefore covers the entire
physical spawn list.

`At.replayFork` records a local replay contract and recursive
continuation certificates after every finite sequence of compatible
foreign effects. The quantification includes components at indices
that can become live later. A foreign update extends the history;
an append narrows the eligible indices of all deferred children.
The existing safety, return, and fair-round theorems consume the
new case through `Growing.selected`. A replay plus fork always takes
at least one source selection.

`Growing.certify_store_fork` constructs replay from a stable
operational write permit, the admitted overwrite effect, and parent
and child certificates in the overwritten world. The checked fixture
has two pending forks with source prefixes on disjoint initialized
roots. Before the first source birth its store and poison discard
change byte `(2, 0)` from `8` to `22`, keep byte `(1, 0)` at `7`,
and keep the pool length at three. The other source fork then
writes `21` to `(1, 0)`; the children are appended at slots three
and four and the original slot runs again. The target bytes remain
`7` and `8`. The fixture now classifies both footprints as private
and restores `StateRel Eq` at the final pair of states.
[Checked replay client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Checks.lean)

## Private write restoration and fork ownership

The frozen `source_write_local` opens the interpreted program and
borrow states, the selected source lookup and reachable source
safety. It reconciles the local tag and source heaplet fragments
with the authoritative maps, performs the actual in-range store
with unchanged trees, updates the authoritative source heaplet
and its fragment, and returns the tag and updated fragment when
closing. The protected Example 18 store instead uses the Active
tag, its ensuring-access call fragment, and the corresponding
tree-simulation and protector reasoning. The closest Lean data
for the local case are `StateRel`, its `HeapletView` local
classifier, source well-formedness, and the concrete rooted
byte. For the protected case they are `ProtectedScalar` and
`ActivatedRetag`, with `store_protected_zero` covering the existing
tree-changing Example 18 step.

`Ownership.restore_write` inverts an actual scheduled store
under the sequencing let using the owned rooted byte. It
derives the exact source overwrite, restores `StateRel` and
source well-formedness, updates the selected fragment's value,
and preserves the exact trees and bytes of every sibling-owned
block. It uses the private classification at the written byte
and carries the public scalar relation elsewhere. `Ownership.replay_owned_write`
adds the actual poison discard and produces the scheduler
effect from that proof. The owned fork adapter derives
interference compatibility, including preservation of pending
siblings' permits, from the disjoint indexed block assignment
and that restoration. The replay client uses the derived
effects and restored world for both physical forks.

At the fork, the frozen `sim_fork` closes the state
interpretation around the pure append and uses separate
continuation proofs for the parent's poison and the child at
its fresh thread index. The Lean `split_at_fork` proves
well-indexed ownership at the physical append, and
`split_byte` and `split_sibling` move or retain actual byte
fragments according to the selected parent's block split.
The fixture splits block two to appended slot three while
preserving block one's fragment at slot one. That component
adapter keeps a fixed assignment. The assignment-changing
scheduler below incorporates the split directly.

The local-byte projection has no Iris authority, linear
fragment updates, program ghost assertions, taint or
public-call ghost state, or general `tag_interp` and
`call_set_interp` proof. The split proves exclusive block
assignment in the model and the indexed byte evidence. A
guarded simulation of each continuation that consumes the
corresponding Iris resources and proves its `ext_rel` result
obligation is still needed for arbitrary contexts.
[Ownership statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/Thms.lean)

The local certificate still admits only the selected
`seq (fork child) parent` shape with fixed installed tables and
certified finite descendants. The frozen clause is quantified over
programs, a safe source pool, and a filling context. Extracting
this local contract there would require preserving both
`has_prog` assertions and rebuilding `bor_interp` after the actual
source replay and the two primitive steps. In particular it must
update the authoritative call, tag and heap-view maps with their
fragments, maintain the call-set, tag and state well-formedness
relations, and justify any source-only byte change either by the
public scalar relation or by private heaplet ownership. It must
then split or retain those resources for the selected continuation
and the fresh indexed child under the guarded relation and its
`ext_rel` result obligation. The model certificates require those
continuation witnesses and their explicit effect stability; a bridge
from arbitrary `state_interp`, arbitrary filling contexts and
unbounded spawning remains open.
[Growing statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Thms.lean)
[Literal statement](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Literal/Thms.lean)
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Literal/Checks.lean)

## Assignment changes in the growing scheduler

`Ownership.Dynamic.WithPlans` carries the current block assignment,
the two physical pools, `StateRel`, source well-formedness, and
the private roots needed by each residual plan. At a certified
fork the existing physical inversion identifies the singleton
child and the exact poison continuation of the parent. The
child's residual plan lists the roots it and its descendants
need. `fork_step` transfers those blocks to the actual pre-birth
pool length, retains the parent's disjoint roots, and frames every
other slot, including roots promised for later births. The heaps
and trees remain identical to their respective pre-birth states.
`AssignmentStep` records that exact split on birth and preserves
the old assignment on other steps.

`store_step` matches the actual target discard with a source
write and discard on the selected slot. It takes the write
permit from the **current** assignment. It restores the world
and source well-formedness through `replay_owned_write` and
preserves the byte and tree of each foreign root. The unchanged
scheduler runtime receives the matched physical steps.
`selected_ranked` preserves all old ranks and gives the newborn
rank zero. Every match has a positive source selection. The
existing `Fair.match_indexed_rounds` is used with the current
assignment existentially carried in the pool relation at each
boundary. Its coverage premise follows from both sides having
live or returned code at the same indices. The protected caller
component, target stutter, and asynchronous completion are
outside this adapter's certified plan grammar.

The checked run starts with two initialized private roots
assigned to the parent. The child at slot two takes its first
selection through the root for block one. Its physical source
schedule writes `23` and then discards poison at slot two,
returns `47`, and leaves the parent's root for block two at `8`.
The checked target fair run includes that child selection and
a later parent store. An actual installed memory-free self-call
then keeps the old slot zero running, giving a nonempty infinite
suffix for the existing fair matcher.
[Checked assignment-changing client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/Dynamic/Checks.lean)

The user of this adapter supplies the initial pure world, rooted
fragments, and finite separated plans over fixed tables. In the
frozen proof the guarded continuations must be established for
arbitrary installed programs and source evaluation contexts under
reachable source safety. Deriving those continuations still needs
Iris authority and fragment updates for the call, tag and heap-view
maps, the program assertions and full borrow interpretation, and
the postcondition for each child at its `ext_rel` index. The pure
block split records where the checked resources go at the append.
It does not establish those higher-order Iris obligations.
[Dynamic ownership statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/Dynamic/Thms.lean)

## Iris ownership of the private source heap view

The frozen heap views use two names at the same
`ghost_mapG (tag * block) (gmap Z scalar)` functor. A heaplet
fragment holds the offset map for one tag and block. Local and
unique heaplets use `DfracOwn 1`, and public heaplets use
`DfracDiscarded`. The map view combines fractional ownership with
discrete agreement on the whole offset map. Authority and any valid
fragment give an exact lookup. Replacement needs the full authority
and the full fragment at the selected key. The local source-write proof
uses the separate local tag fragment to derive the physical access,
updates the source view, keeps the target view and other keys, and
restores both programs and the borrow interpretation before resuming.

`Ownership.HeapView` uses Lean Iris `GhostMapG`, whose `HeapView`
uses `Agree (DiscreteO V)` over the finite map. Its interpretation
`Projects` relates a partial source map to the physical source heap
by exact lookup at represented offsets. In this slice each represented
block has only one tracked tag. This excludes another view of the byte
being written. The frozen `tag_interp` instead relates both views to
tag authority, checks agreement of domains on each tag and confines
each tag to a block. It requires heap agreement when the tag controls
the location. Its local write proof uses control and invalidation to
restore other tag views.

`write` uses the actual Iris basic update for the selected full view
at offset zero and preserves any separating frame. `fragment_valid`
derives authority agreement and physical byte validity for any
compatible fragment, including a fragment framed across the write.
`excludes_duplicate` rules out any other same-name, same-key fragment
alongside full ownership. `store_step` uses the physical store and
discard at the selected slot and returns updated interpretation,
`WithPlans` (including `StateRel` and source well-formedness), and
the exact sibling frame. `frame_sibling` transports the sibling's
physical permit with its existing ghost fragment.

`fork_step` preserves the authoritative map and routes each consumed
fragment under the split at the actual append index. The assignment
index selects which continuation receives the fragment. The fork
entailment uses the original fragment once and preserves an arbitrary
separating frame. The checked client reuses the physical fork and
child selection above. It carries the parent's fragment through both
steps, writes `23` using the transferred fragment at slot two, and
observes that slot returning `47`.
[Heap-view statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/HeapView/Thms.lean)
[Checked resource consumer](../../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/Dynamic/Client.lean)

The frozen fork rule keeps `state_interp`, resumes the parent at
its old index and gives each child a guarded simulation at
`length T_s + π'` with `lift_post (ext_rel (length T_s + π'))`.
Tree Borrows defines `ext_rel π r_t r_s := rrel r_t r_s`. Thus
the index is on the continuation obligation and the generic
postcondition, with the same result relation at every index in
this model. Pointer results require public tag ownership and call ID
results require the persistent `pub_cid` fragment. They have no
separate thread-index resource algebra. The Lean assignment determines
where the private fragment goes in the certified plan. Establishing
the frozen continuation requires proving the guarded parent and child
simulations with those resources and re-establishing the full
interpretation under arbitrary source pool fills and reachable source
safety. The target view, tag-kind authority, call/protector authority,
public-call and taint interpretations, installed-program agreement,
and the resource-bearing result relation are outside this slice.

## Tag kinds and public view invalidation

The frozen `tkmap_view` authority records a tag kind and a payload.
Tree Borrows uses the unit payload. At a key, its fragment algebra
combines tag kinds with discrete agreement on the payload. Local,
Reserved unique, and Active unique are exclusive summands. Public
is the shareable summand. Authority and a fragment determine the
same kind and payload at that key. The frozen update requires full
authority and a non-public fragment. Exclusivity rules out a frame
at that key, so the update can replace the kind and retain other
entries.

The Lean `Ownership.TagView` API realizes the unit-payload fragment
rules using the existing Iris ghost map. A private kind uses a
full fragment and a public kind uses a discarded fragment. These
four exposed fragment forms have the same same-key compatibility
rule as the frozen tag fragments. The underlying ghost-map algebra
also supports fractions outside this API. `lookup` establishes the
exact kind, `compatible_same_tag` establishes that sharing requires
two public fragments, and `update` changes a kind with a private
fragment. A change to public updates the exact kind before discarding
the new fragment. The checked private store `local_store` keeps the
local tag authority and fragment, uses the existing physical
private-write proof, and returns unconditional local control.

`PublicViews` combines tag authority with the separate target and
source ghost heap maps. Its logical projection covers public entries,
enforces per-tag location-domain agreement and one block per tag,
and lets multiple tags represent one byte. `public_lookup` recovers
the exact authoritative kind and the corresponding conditional
control facts in both heaps. Public control requires an initialized
Frozen item and the frozen parent, descendant, and cousin
conditions whenever the item meets the live precondition.
Absent tags and initialized Disabled items do not meet that
precondition.

`public_store` restores this interpretation across an actual
one-byte integer store in the activation runtime. Outside the
written byte, the item membership, metadata, effective permission
and heap lookup needed by the interpretation are transported.
At the written byte, a post-item meeting the live precondition
would trace back to a pre-item meeting it. The successful write
keeps an initialized Disabled item disabled and turns an
initialized Frozen item into initialized Disabled. Therefore the
public view at that address cannot still control its old scalar
on the source. Both authoritative heap maps keep their original
contents and preserve existing fragments. The checked physical
client stores `23` through the root of a block with two live
Frozen children. Both source children become initialized Disabled
and both represented views retain `11`. The target and its live
public control stay as before.
[Tag-view statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/TagView/Thms.lean)
[Checked aliases](../../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/TagView/Client.lean)

The public restoration theorem takes the physical write as a
premise. Its writer can be outside the represented public maps.
The private-store adapter uses the earlier singleton local-root
permit. Restoration of mixed public and unique views with the
well-formedness, protector, and tag-transition obligations in the
frozen unique clauses remains open, as do the combined borrow,
call/program interpretation and guarded `ext_rel` continuations.

## Mixed tag interpretation for source stores

The frozen local source write uses unconditional local control.
The writer is the only tag in the allocation, so an overlapping
public view can only be dormant there. The frozen protected Active
source write uses the unique control clause, a live protector with
ensuring access, and source well-formedness. It updates only the
source heap view. The frozen paired activation rule can start with
a Reserved writer and live public cousins. That rule changes both
heap views and the writer's tag kind when it activates.

`TagView.Mixed.Views` owns one tag-kind authority and one heap-view
authority per side. An entry may represent a local root, a physically Reserved or
Active live-protected writer, or a public tag. One
block per tag, tag freshness, nonempty local heaplets, and paired
location domains are checked. Distinct public aliases may overlap
the written byte. The store's separation premise keeps other
private entries off the selected block and admits public entries
on that block without a byte-separation condition.

`Mixed.store` consumes the full fragment for the written signed
offset. Agreement recovers the exact tag and the old heaplet.
The proof inverts an actual one-byte integer store and transports
the local singleton or the protected Active writer shape through
the permission-table transitions. It derives conditional public
control from the actual write, and `alias_disabled` gives the
initialized Disabled status of any represented public item on the
written byte. The Iris update replaces just the selected
`(tag, block)` entry. It retains the target authority, the unchanged
tag-kind authority and compatible framed fragments, including
discarded fragments at other keys of the same source authority.

[Mixed statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/TagView/Mixed/Thms.lean)

The source-only store takes the runtime step as a premise. For an
Active tag, both sides use the physically Active, live-protected
shape. Wider selected heaplets, private sibling entries on the
written block, and the general conditional unique control remain
open.

## Paired Reserved-to-Active ownership update

The protected branch of frozen `sim_write_activate_general`
first extracts both selected heaplets and the tag kind from
authority agreement. Its nonempty paired write updates both
heaplet fragments and their two authorities, then changes the
unique kind to Active. The later `source_write_protected_active`
uses the resulting Active kind and only updates the source.

`Mixed.activate` starts with the Reserved fragment and two full
one-byte heaplet fragments under the original names. The two
actual runtime steps yield the Active writer shape on both sides.
The item inversion retains the writer and protector metadata and
uses the physical permission table for Reserved activation.
The public invalidation theorem checks every represented public
item at the written byte on each side. The mixed interpretation
restores all the other keys under the existing separation policy
and preserves location domains. The three authority updates
compose into one framed Iris entailment. Its result is directly
accepted by `Mixed.store`.

The checked run allocates the tag authority and both mixed views
at the incoming Reserved state, with two live Frozen cousins on
the written byte. The actual target and source activation stores
write `17` and `19` respectively and both disable the cousins.
The next source-only store changes the same full source fragment
to `23`. The target full fragment still records `17` and all
four persistent public fragments retain `11`.
[Checked mixed run](../../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/TagView/Mixed/Client.lean)

The protected Rocq rule also requires the full call-map fragment
`c @@ M`. For each written byte it requires an ensuring-access
entry. In the one-byte case this is `M !! tag = Some L` and
`L !! loc = Some (EnsuringAccess ae)` for some `L` and `ae`,
interpreted by `call_set_interp`. The supported Lean Reserved
shape records an unconflicted initialized writer with a live
physical protector and Active ancestors. The mixed activation
theorem takes both physical stores as premises.

### Strong ensuring-access call resource

`CallResource.Authority` owns the finite call table, with the
same call-to-tag-to-location payload type as the frozen map.
`CallResource.Fragment` owns the full payload of one call and
is exclusive at that call ID. `Interprets` checks that mapped
calls are live and mapped tags are fresh and belong to at most
one call. In the strong ensuring-access slice, each mapped
location also has the exact tagged item and strong protector
for that call in the physical tree, with enabled permission
when initialized. `ensuring_access` derives this placement in
both states by combining full fragment ownership, exact
authority lookup, and the nested tag/location lookup.
[Lean call resource](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Thms.lean)

A live physical guard says that the item's protector call is
live. The owned nested `Ensures` lookup additionally identifies
the precise call, tag and byte. Even with that lookup and the
certified Reserved control, a different initialized foreign
item with an active protector would block the write.
`reserved_reducible_iff` isolates that blocker for a literal
one-byte integer store. `source_clear_of_safe` proves its
absence by inverting reducibility at the actual reachable
source slot.

`frame_writes` restores each interpreted call entry after a
physical write and preserves the full authority and any Iris
frame. In `activate_from_source_safe`, that restoration
composes with the existing mixed tag-kind and heap-view
update. The same call table and full call fragment survive,
while the Reserved fragment and both full byte views change
and the public-alias status is derived. The supported mixed
view separation premises still apply.

Weak ensuring access with the no-children condition and the
deallocable interpretation are open. Full `state_interp`
still requires the remaining borrow invariants, state
relation, program resources, and call creation and exit
updates. The guarded `ext_rel` continuation and its connection
to the simulation fixpoints and adequacy also remain open.

### Directional protected activation

In the frozen protected activation proof, source pool safety
supplies the source memory access. The forward
`trees_equal_allows_more_access` law and borrow well-formedness
supply the target access. `trees_equal_preserved_by_access`
restores the relation. Frozen `state_rel` uses equality of
the live call sets when interpreting both trees. Tree
agreement preserves tag membership, relatedness, exact
protector metadata, and initialization, while permitting
directional differences in permissions.

Lean's `clear_directional` uses `BlocksEqual` to align the
selected numeric lookup by path and match each foreign item.
Initialization is equal in every constructor of `PermEqUpTo`.
`SelectedGuardsAgree` identifies the active flags of the
protectors in the selected block, permitting additional live
calls elsewhere. Inverting the actual source access rules out
each target blocker. `match_activation` constructs the target
store using this fact and the target Reserved control.
`activate_from_source_safe` obtains the actual source step at
the reachable slot and uses that matcher under the full call
fragment and mixed views.

`blocks_after_activation` restores `PermEqUpTo` at the written
byte from the two actual effects. The relation's constructors
agree on whether a permission is interior-mutable except
for the shared disabled-ancestor constructor. For that case
the frozen proof preserves the same ancestor tag in each
post-tree and proves that the resulting initialization flags
agree. Its general access theorem assumes well-formed trees,
parents at least as active as their children, and the
no-active-cousins condition on both sides. The narrower
disabled-ancestor lemma assumes a present accessing tag and
a successful access on a well-formed tree.

`disabled_after_mapped_write` proves the corresponding
irreversibility for a full one-byte sparse write. A literal
Disabled ancestor rejects local writes. If the ancestor is
lazy and pseudo-disabled, its witness is an initialized
protected Active cousin. Both paths cannot be prefixes of
the accessing path, so a local write to the ancestor would
apply a foreign write to the cousin and be rejected. The
successful write therefore acts on the ancestor as a foreign
write. That effect turns non-interior-mutable permissions
into Disabled, so the resulting ancestor is literally
Disabled. The preserved paths, actual per-item effects, and
protector-guard agreement discharge this branch without an
additional `StateWF` premise. Offsets outside the write keep their effective
permissions and witnesses. The shared allocation domain,
ordered paths and exact protector metadata of `BlocksEqual`
remain in force.

`state_after_activation` also restores the existing Lean
`StateRel` when starting from that interface. It uses its
frozen equal-call-set clause to derive guard agreement and the
existing projected call-payload membership to make the
written byte private. The Iris rule keeps the call fragment
and the existing mixed-view separation conditions.
The physical client has equal call sets and a descendant of a
shared disabled ancestor. The source writes `19` and keeps the
descendant's `ReservedIM` permission. The target writes `17`
and keeps the descendant's `Disabled` permission. Its
post-states satisfy `StateRel` with the new Active heaplet.
[Checked directional client](../../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Client.lean)

The full frozen access law also treats reads and accesses
that skip strict descendants. Full `state_interp` still
requires combining both state well-formedness proofs, program
resources, tainted tags and public call IDs with the
authorities, the complete tag and call interpretations, and
state relation. This store rule covers the existing strong
ensuring-access activation slice. Guarded `ext_rel` resumption
and its adequacy connection remain open.

### Protected store step and continuation

The frozen `sim_lift_base_step_both` opens `state_interp`
under the selected source lookup in a filled expression and
source-pool safety. It first proves target reducibility. For
every actual target step it then returns an actual source base
step, the interpretation with the updated source slot and
appended children, and the recursive simulation at the same
index and postcondition. The protected write returns poison on
both sides, produces an empty spawn list, and passes to that
continuation the Active tag fragment, both updated byte views,
and the full call fragment. The interpretation contains both
program resources and the full `bor_interp`.

The frozen open-call arm has a distinct continuation. It
supplies `ext_rel π` for the call arguments, and after paired
lookup and dispatch it accepts arbitrary results with
`ext_rel π` and resumes the filled continuations in the
greatest recursive relation. In Tree Borrows `ext_rel π`
specializes to the persistent `rrel` on values and places,
including public tag or public call-ID ownership where
required. The call-closing proof composes this continuation
with the installed program relation. The closed paired step
arm recurs through the greatest fixpoint after source progress,
whereas a target-only step recurs through the least fixpoint.

`CallResource.Simulation.World` combines the checked call
authority, mixed views and the existing pure `StateRel`.
The latter's path-indexed call payload and private heaplet
predicates are projections of the same tables. The exact
nested call lookup yields membership in the projected payload.
Actual writes preserve the layout used for that projection.
The resulting Active private witness comes from the updated
tag kind and target view, while the other private witnesses
retain their entries. `match_write` closes this combined
world after an actual source write and a derived target write.
It returns the updated writer fragments, the unchanged full
call fragment, and the arbitrary Iris frame.

`selected_write` takes actual reachable source pool safety
and the two selected literal redexes. It gives target
reducibility and a linear handler for every actual target
selection at that slot. Inverting the target write pins its
unique physical successor. The handler constructs the source
selection and derives the poison continuation lookups at the
same index, lookup preservation for the other slots, and
unchanged pool lengths. The restored world and fragments are
available at those exact successors. The checked consumer
`write_then_resume` supplies a physical target selection to
this handler and takes the actual anonymous let on both sides,
obtaining each tail at the same index with the restored world.
[Lean rule](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Thms.lean)
[Checked consumer](../../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Client.lean)

The supported redex is a literal one-byte integer store under
an anonymous let in the no-fork activation runtime. The Iris
world uses strong ensuring access, mixed-view separation and
the existing pure scalar relation and equal-call-set clause.
The output is an Iris update with a physical step handler.

### Guarded paired-step judgment

The frozen `csim_expr` nests a least fixpoint for target-only
steps inside a greatest fixpoint for matched progress. Its
paired arm takes the interpretation and the selected source
lookup under a fill, proves target reducibility, and handles
every actual target step. A finite source-only replay may
precede a source primitive step. The parent resumes at its
original index with the same postcondition, while each child
gets a fresh index and an external-result postcondition.
The lifting rule for paired base steps uses an empty replay.
The frozen greatest-recursive premise is given directly in
the matched arm of the BI fixpoint. The explicit Iris later
in Lean is part of the local contractive formulation below.

`Guarded.Sim` is an Iris OFE fixpoint indexed by a logical
phase, physical slot and the two no-fork pools. Its body is
the Iris BI least fixpoint of `layer`, with the outer
continuation held fixed. The position type has the discrete
OFE, and the target-only branch uses its inductive argument
positively, giving the monotone predicate required by Iris.
This uses the existing `bi_least_fixpoint` and
`least_fixpoint_iter` rather than requiring a uniform natural
bound on all target selections. The outer operator remains
contractive through the least encoding because its recursive
argument occurs only under the matched arm's later.

Opening the least layer takes the world and linear slot
bundle at the physical pools, with current source-pool
safety and existing selected slots. The terminal arm permits
finite source-only replay before returning the world and
establishing the given Iris postcondition. Otherwise target
reducibility precedes a handler for every actual target
selection. For each successor the handler returns either the
restored input and least continuation at the exact original
source pool and slot, or a finite source replay, then a
positive physical source selection, and the restored input
together with the outer continuation under later. The source
replay and positive step sit outside the later. The
target-only branch uses the least induction rule. The same
postcondition parameter applies in both layers.

`unfold_least` and `least_iter` give unfolding and induction.
`least_zero` introduces empty terminal replay and
`least_stuck_post` extracts the terminal arm if the actual
target has no selection at this slot. `least_target` introduces a target
selection, while `select_actual` applies the handler to its
actual successor and `target_resume` opens the restored
input without paying a later. For paired progress,
`advance_resume` exposes the source replay endpoint, the
positive step, and the combined nonempty same-slot run. It
uses the restored input to open the successor judgment within
the same later.

`Guarded.protected_write` consumes `Simulation.selected_write`
with the exact literal-redex lookups. It keeps the continuation
as a linear frame until an actual target selection, obtains
the actual paired source step, and passes the restored world
and Active fragments to the guarded continuation at the same
postcondition. The next source safety follows by prefixing its
reachable runs with the matched physical step. The rule works
for any guarded continuation that accepts the two actual
poison-resumption lookups and derived alias status.
`Guarded.protected_after_let` checks the mixed case in the
same judgment. A target-only anonymous poison binding has a
unique physical successor and preserves the target shared
state, so the Reserved world and full writer bundle can be
reopened at that successor while the source store stays
selected. The next paired rule performs the two actual
protected stores and enters the guarded continuation with
the Active world. Both pieces quantify over every actual
target successor and the client supplies no matched trace.
[Lean guarded judgment and protected rule](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Guarded/Thms.lean)

### Finite source replay

In frozen `csim_expr_inner`, the terminal replay is chosen
when opening the interpretation, with the target unchanged.
In the paired arm, the source replay and its final primitive
step are existential witnesses inside the handler for each
actual target successor. In the target-only arm the source
pool stays exactly the same. The general frozen
`csim_step_source` rule absorbs a prefix into these arms, and
uses the last source step to change a later target-only match
into positive source progress when the prefix is nonempty.

Lean's `Replay` is an actual `PoolSteps` derivation with a
finite schedule consisting of the selected slot. The replay
preserves every other thread lookup and the pool length.
`replay_input` uses a resource update at the exact physical
endpoint, with the target pool fixed, and derives source-pool
safety there by prefixing arbitrary reachable runs.
`least_finish_after` uses the resulting input to establish
the terminal postcondition. The paired branch quantifies
over actual target selections before supplying the source
replay and its separate positive step. Replay has no
standalone recursive arm.

`protected_source_let` certifies a source-only anonymous
poison binding while the target store remains selected.
The binding preserves both heaps and the Reserved resources.
`protected_replay` then uses the actual source reachability
witness with the checked paired-write rule. The continuation
receives the combined source schedule `[i, i]`, the exact
resumed lookups relative to the original pools, and the
Active resources at the original postcondition.

This covers replay at the two frozen endpoints in the
existing no-fork runtime. The unrestricted
`csim_step_source` composition across an arbitrary
target-only continuation would require the corresponding
last-source-step conversion between the least and guarded
outer layers. Full `state_interp`, fresh-child judgments and
behavior adequacy for this Iris judgment remain open.

### External-call handoff and closing

Frozen `sim_expr_inner` opens an external call before looking
up the body. It extracts the target function name, evaluation
context and actual argument, replays the source to a call to
the same function, and exposes `ext_rel π` on the arguments with
the restored interpretation. Its continuation consumes the
relation on arbitrary results at the original slot and
postcondition. The outer operator there is a BI greatest
fixpoint. In `open_to_closed`, physical source safety supplies
source lookup. The source-indexed `prog_rel` supplies the target
lookup and an Iris body relation from related arguments to
related results. The closing proof matches the pure dispatch
and uses `sim_expr_bind` to run the applied bodies with the
original evaluation contexts as their continuation.

Lean's `External.Request` is a handoff from the existing
no-fork judgment's input. For two literal calls in let RHSs,
`expose_call` derives safety at the actual source replay
endpoint and carries the restored world and linear slot
resources there. It records the related actual arguments and
the original slot's linear `External.Resume` continuation.
`resume_let` accepts arbitrary related results at physical
pools with those results in the RHSs. It matches every actual
target binding with a positive source binding at that slot,
then resumes the original postcondition under the existing
guard. The proof uses the same runtime for dispatch and
binding. Its target-only layer keeps the same rules.

`close_returning` closes this handoff for installed bodies
whose applications are immediate results. It obtains the
source entry from reachable pool safety and the target entry
from the local source-indexed contract. That contract
transfers the argument relation to the returned values.
The two physical `CallPS` reductions preserve the states,
and the matched successor is the actual pair of filled
result lets. The caller's subsequent binding is a separate
physical pair of steps. The protected `g` client passes a
public pointer through the two installed identity bodies
and the named result binder. Its postcondition observes both
physical result slots, retains the writer and call fragments,
and derives the live strong protectors from the call
authority and the ensuring-access fragment at the return
pools.

The public Iris result slice includes integers, function
pointers, public-tag pointers and places of equal size,
and the directional source-poison case. The frozen public
call-ID case still needs its persistent public-call resource.

### Effectful installed-body bind

The frozen bind proof composes the two evaluation contexts
when opening the source interpretation. It handles body
completion by opening the continuation at the actual replay
endpoint. If the continuation takes only a target step and
the source replay was nonempty, the last physical source
step supplies the positive match. For the body step arm,
target-only progress stays in the least part, and positive
source progress permits recursion in the outer part of the
simulation. The installed-table relation quantifies over
every related argument pair after fixing the source-indexed
target entry.

Lean's `bind_post` proves the postcondition composition for
the guarded no-fork simulation on the actual filled pools.
Its linear consumer is quantified over every body endpoint
and must give back the local resource bundle with the caller
simulation there. It uses least induction for target-only
body steps and Löb induction for matched steps. The
`resume_replayed` lemma composes terminal or matched source
prefixes as physical schedules at the same slot. For a
target-only continuation after positive source replay it
uses the last selection as the matched step, then resumes
the continuation under the guard. Endpoint source safety
follows by prefixing reachable runs.

`Installed` fixes the target entry for each actual source
lookup before quantifying over the paired argument values
and admitted positions. Admission can tie the world and
resource indices to the argument pair. The local body
contract proves an Iris simulation of the applied bodies
inside the caller's let, with `BodyResult` as its postcondition.
The postcondition holds the related results in the actual
RHS slots and returns the linear slot resources.
`close_installed` derives source lookup from physical pool
safety, matches dispatch, and uses `bind_post` to apply the
original `Resume` at the result pools. Its continuation uses
the same slot and caller postcondition.

The `f` client derives this installed-body contract for paired
protected stores followed by returning the actual argument.
The physical store under the let uses the existing
Reserved-to-Active restoration rule. The body carries the
public argument through the updated world and writer resources,
then matches the inner poison binding to expose the results.
The caller subsequently binds the results at the original
slot. Its postcondition retains the call and writer
fragments and derives the live strong protector in both
return pools.

### Transport through runtime let frames

The frozen `sim_expr_bind` opens the body under the composed
source evaluation context. Reducible body steps lift to that
context, and a physical step of the filled target must
reduce the running hole. The result clause opens the
continuation at the filled values after the actual source
replay. These obligations are separate from table lookup.

The Lean frame theorem composes stacks of runtime let RHS
frames from the hole outward. Filling modifies only the
selected slot. It preserves the sparse state and length,
and commutes with physical selections at sibling slots.
It lifts a selected body step and inverts every selected
filled step while the hole runs. A returned hole uses the
runtime's result thread constructor. At that boundary the
next selected step binds the innermost let and leaves the
outer frames around its result.

The projection of reachable source safety uses a canonical
selected slot: any running thread there contains a non-result.
The runtime establishes this condition when it installs
an applied body and preserves it through physical selections.
The proof lifts arbitrary reachable source schedules into
the filled pool. Sibling steps use their unchanged lookup,
and selected steps use running-hole inversion.
After matched progress, filled safety is derived by prefixing
with the lifted source replay and physical step.

`Frame.transport` lifts the existing guarded simulation and
its postcondition with equivalences for the world and linear
slot resources at corresponding pools. The input uses the
safety projection. In the target-only case the actual
source pool stays fixed and the proof uses least induction.
In the matched case it lifts the finite source prefix and
the positive source selection and uses the guarded
hypothesis at that physical successor. Terminal replay
keeps the target fixed and maps the postcondition at the
actual source endpoint. Filling carries the logical phase
and slot through every branch.

`Frame.close_unfilled` derives the existing installed-closing
interface from a body judgment for the unfilled applied
functions. Its terminal postcondition requires two actual
result slots, the external relation and the linear bundle.
Filling makes those results the caller's RHSs before the
original resumption consumes them. One unfilled protected
`f` contract serves both the named caller returning the
pointer and the anonymous caller discarding it and returning
17. Both callers retain the live strong call fragment and
writer ownership.

Transport covers stacks of let RHS frames. Installed
closing plugs one caller let and uses its existing return
rule. Further evaluation frames require their physical
lift, running-hole inversion and return rule. The
authoritative program interpretation, full `state_interp`,
open greatest fixpoint, and behavior adequacy remain open.

[Lean runtime frame transport and installed closing](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Guarded/External/Frame/Thms.lean)

### Finite adequacy of the guarded no-fork simulation

Frozen `msim_step` uses the simulation at the selected
thread to build a physical source prefix. `msim_steps`
concatenates those prefixes. The safety proof uses the
terminal-or-reducible split, and `msim_return` finishes
the source threads whose targets have returned. The final
observation projection in `slsls_adequacy` consumes the
returned relation under the interpretation. The frozen
proof uses satisfaction for a whole pool of local
simulations. Its fair-divergence clause has its own
pool argument.

The Lean theorem takes an actual finite schedule that
selects the original simulated slot, an initialized
`Input` and `Sim`, and a projection from the logical
postcondition to a pure terminal observation. The initial
basic update may allocate existential ghost names. The
source-safety premise is the physical `PoolSafe` in that
input. A postcondition used for termination must exclude
a further physical target step at the selected slot.

`extract` uses least induction for target-only selections.
It uses a smaller natural-number budget under the later
after an actual positive source match. It composes the
source replay and positive selection before appending the
inductively obtained suffix. At the target endpoint, the
terminal case contributes the actual source-only replay.
The progress case exposes the next actual target selection.
`UPred.modal_soundness` consumes the basic updates and
laters around the resulting plain assertion, and
`UPred.pure_soundness` gives the physical outcome. The
proof threads the world and local resources through the
Iris handlers while reducing the finite budget. The
UPred rules apply directly to this basic-update judgment.
Lean's separate WP adequacy theorem threads its language
state interpretation and later credits.

An actual target return excludes the progress branch.
`singleton_adequacy` covers every physical target schedule
from a singleton because all selections there use slot
zero. It derives reachable target safety and matches
finite returns. The initialized client allocates tag
authority and checks a run over `Sparse.empty` with a
target-only binding, a paired binding, and a final
source-only binding. The installed protected `f` consumer
uses the same extraction with an explicit initialized
write world and public-tag input. Its pure observation
retains related returned values and live strong protectors
in both physical endpoint heaps.

Empty-main program initialization still needs to construct
the world and simulation from the installed entry program.
Finite extraction covers the designated slot and gives
full target safety for a singleton. Arbitrary interleavings
require a logical pool invariant containing the other
threads' simulations. Coherent divergence, growing pools,
and the full frozen `state_interp` remain open on this Iris
path.

[Lean finite adequacy](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Guarded/Adequacy/Thms.lean)

### Empty main for the installed protected writer

The frozen entry is the singleton `main` call on a poison argument
and empty physical state. The Lean client uses that entry in the
existing `Entry.Scheduled.Step` runtime. The installed `main` performs
a one-byte allocation, takes the public root pointer, opens a call,
and executes its mutable function-entry retag. The retag's physical
implicit read initializes the Reserved child. The installed `f`
receives the public root and writes through the protected child.
The target writes 0 and the source writes 10.

`entry_initializes` gives the nine actual selections to the call
boundary and allocates the four empty ghost authorities under a basic
update. As in frozen `sim_alloc_public`, the root adds a persistent tag
fragment and no private heap view. Opening the call adds a full empty
payload. The retag extends that same token with a fresh tag's strongly
ensuring-access entry and inserts the Reserved tag and its two full
byte views. The physical post-retag tree and heap establish `StateRel`,
the call interpretation, and mixed view control. These resources and
derived source safety supply the initialized `Input` for the installed
body. The reuse rule `own_retag` is the frame-preserving ghost update
with fresh tag/view keys and explicit pure endpoint interpretations.
The empty-main proof establishes those interpretations for its actual
retag.

`match_return` applies to every actual finite target schedule from
this installed entry whose slot returns. Primitive uniqueness forces
the prologue. Reachable progress in the post-entry fragment rules out
the added entry events after the prologue, so the actual suffix is a
run in the guarded finite adequacy theorem. The resulting source
replay starts at the original empty pool after reattaching its physical
prologue. Both endpoint heaps carry the specified write and a live
strong protector. The concrete 13-selection target run returns the
public root, as does the extracted source run. The endpoint is before
any `EndCall` or deallocation, and the write values are physical
heap observations at the private byte. Reachable target and source
safety follow separately from physical step coverage.

The two installed tables are fixed. This proof initializes the four
authorities used by the protected writer. The frozen initializer also
allocates program, public-call and taint resources and establishes full
`state_interp`. Cleanup, arbitrary contexts, divergence and
concurrent scheduling remain outside this Iris client.

[Lean empty-main interface](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Guarded/EmptyMain/Thms.lean)

### Closing and freeing the installed protected writer

The cleanup variant uses the same allocation, retag, and installed
writer under an anonymous outer let. After the call returns, the
target byte is 0 and the source byte is 10. The protector is still
live at that checkpoint. The source then physically rewrites its
byte to 0 using the full Active view. This is where the scalar
relation needed by frozen `sim_make_unique_public` is established.

`Cleanup.publish` changes the writer tag to public on the original
authority, consumes both full view fragments, and deletes their
entries. It empties the full call payload by relinquishing its one
tag's ensuring-access entries, as in
`sim_protected_unprotect_public`. The physical call and permissions
remain live at this ghost update. The rule derives public byte
agreement from the held views and does not equate the earlier writes.

`Cleanup.close` uses the actual activated snapshot and its covering
plan to match every target `EndCall` successor. The permission fold
runs under the old call set. The rule consumes the empty full
`c @@ ∅` fragment and deletes the corresponding authoritative entry,
then restores the interpretation and `StateRel` at the physical
endpoints. The reusable slice allows a frame compatible with this
update. Its public world has no represented heaplets and its call
authority has one owned payload. The frozen rule also restores
other represented heaplets and unrelated call entries.

The two physical frees use the now-public writer tag. The actual
deallocation checks the whole one-byte allocation and excludes
live strong protectors. `Cleanup.free_public` restores the public
world after the heap and tree are removed. Persistent tag ownership
can survive deallocation in the frozen public-free rule. The
program returns the integer 17 and never returns a pointer into
the deleted block.

For the fixed installed tables, the existing forced-prefix
scheduler proves reachable safety and decomposes every returning
target schedule at the still-protected write checkpoint. The
matched source run uses the close and free effects extracted from
the Iris update. Both final heaps and trees are empty, and the
opened call is absent. The observed 0 and 10 are at the intermediate
heaps. This covers finite singleton, no-fork schedules. Arbitrary
contexts, divergence, concurrency, program ghost ownership, and
the full frozen `state_interp` remain open here.

`Composite.WriteCopy.Example.finite_return_refinement` starts at the
initialized, unframed call to `f`. The separate
`Composite.WriteCopy.Example.Combined.finite_return_refinement` starts at the
installed empty `main` and accepts any physical schedule whose slot zero
returns. The first nine selections reach the actual caller-framed pointer
call. Exact phase inversion transfers the remaining selections into the
framed guarded Iris simulation. Its postcondition is bound to a continuation
that pairs the caller's final `let`, so finite extraction sees the physical
return, not a running `let` with a returned right-hand side.

The source suffix is the replay from that extraction. It transfers to the
installed source without changing its count or endpoint and is appended to
the source's nine-step prologue. The theorem gives the public integer-zero
observation, both well-formed endpoints, and absence of the issued protector
on both sides. This fixed program does not deallocate its cell. The theorem
does not cover arbitrary programs or contexts, divergence, concurrency, or
paper-level adequacy.

[Lean combined finite return](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Composite/WriteCopy/Example/Combined/Thms.lean)

[Lean cleanup rules](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Cleanup/Thms.lean)
[Lean empty-main cleanup](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Cleanup/EmptyMain/Thms.lean)

## Frozen anchors

Paths are relative to `coq_artifact/simuliris/theories/`. The archive
SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/step_laws/steps_opt.v:33–76,311–344,422–433` gives
  Active publication, view deletion and logical unprotecting.
  `steps_refl_endcall.v:25–95` and
  `steps_refl_delete.v:23–89` in the same directory give owned
  call-close and public free.
  `tree_borrows/expr_semantics.v:486–490,521–528` and
  `tree_borrows/bor_semantics.v:918–926,965–978` give their
  physical event rules.
- `tree_borrows/behavior.v:9–34`, `simulation/behavior.v:16–25`,
  `tree_borrows/logical_state.v:1507–1546`, and
  `tree_borrows/adequacy.v:30–48` fix empty program entry, observation,
  ghost initialization and the whole-program adequacy projection.
- `tree_borrows/expr_semantics.v:456–490,505–534` and
  `tree_borrows/bor_semantics.v:880–889,934–945,965–978` give the
  physical reference, let, call, allocation, retag and call-set rules.
  `tree_borrows/step_laws/steps_refl.v:24–73,179–212,253–269`,
  `steps_retag.v:305–326,357–405` and
  `steps_refl_endcall.v:25–45` in the same directory give the public
  allocation, full call token, protected retag extension, and the
  empty-payload requirement of owned call closing.
- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–58,94–114,126–158`
  fixes the terms, logical statement, unknown calls, cleanup, contextual
  corollary and archived assumptions output.
- `tree_borrows/defs.v:130`, `tree_borrows/logical_state.v:1507–1546`,
  `tree_borrows/behavior.v:9–59` and `simulation/behavior.v:15–25`
  fix physical and logical initialization, observations, context
  well-formedness and whole-program clauses.
- `simulation/gen_log_rel.v:29–34,59–72,130–167`,
  `tree_borrows/refl.v:45–61` and `tree_borrows/log_rel_structural.v:45–85`
  fix the logical call and substitution relations, let compatibility,
  and evaluation-context and syntactic-context lifting.
- `tree_borrows/examples/lib.v:7–12,36–65` fixes the local allocation
  and retag macros used by the whole expression.
- `tree_borrows/parallel_subst.v:59–74,111–145` fixes binder masking and
  insertion for simultaneous substitution.
- `tree_borrows/expr_semantics.v:417–441,456–463,468–479,489–510`
  and `tree_borrows/bor_semantics.v:880–889,918–926,970–978` give allocation,
  reference, dereference, let, call, fork, copy, write and protector exit.
- `simulation/closed_sim.v:35–54,133–135,187–192,230–249` distinguishes
  finite source completion, target stuttering in the least fixpoint,
  and source progress returning to the greatest fixpoint with a fresh
  indexed relation for each spawned child.
- `simulation/fairness.v:17–46,198–205,743–774` and
  `simulation/adequacy.v:206–234,261–286` give weak fairness, the
  safe-pool round and delay characterizations, and the extraction
  of safety, fair divergence, and finite result observations.
- `tree_borrows/step_laws/steps_refl.v:287–293,311–325`,
  `tree_borrows/refl.v:432–439`,
  `tree_borrows/step_laws/steps_local.v:219–320`, and
  `tree_borrows/step_laws/steps_prot.v:352–488` fix the fork rule
  and the local and protected source-write ownership restoration.
- `simulation/lifting.v:361–373` and
  `tree_borrows/logical_state.v:1276–1283,1478–1492` give the logical
  call, external result relation, and continuation hypothesis.
- `simulation/language.v:465–477,840–845,875–881,905–916,922–950,973–980` gives physical call
  inversion, lookup from safe source reachability, no-fork replay, and
  pool append.
- `tree_borrows/logical_state.v:165–172,799–828,1253–1283,1478–1487`,
  `simulation/closed_sim.v:629–693`, `tree_borrows/adequacy.v:31–65`,
  and `simulation/adequacy.v:311–354` locate state interpretation,
  call closure, Iris initialization and behavior extraction.
- `tree_borrows/logical_state.v:18–76,575–606,616–620,848–859,1224–1235`
  fixes the separate heap-view names, local/full and public/discarded
  fragments, heaplet payloads and the source-view update.
- `tree_borrows/tkmap_view.v:18–35,95–104,580–603` and
  `base_logic/gen_sim_prog.v:11–15,37–44` fix the separate tag-kind
  authority and installed-program agreement resource.
- From the archive's Iris tree,
  `iris/iris/base_logic/lib/ghost_map.v:14–43,222–231,270–275`
  and `iris/iris/algebra/lib/gmap_view.v:440–470` give the ghost-map
  CMRA, validity of lookups, and frame-preserving replacement.
- `tree_borrows/logical_state.v:377–471,543–590`,
  `tree_borrows/loc_controlled_laws.v:218–258` and
  `tree_borrows/trees_equal/trees_equal_base.v:16–18` fix the
  local and public control predicates, tag freshness, domain agreement
  and public invalidation on a covered write.
- `tree_borrows/tkmap_view.v:65–104,319–369,426–450,729–789`
  gives tag-kind exclusivity, exact authority lookup, and the
  frame-preserving private-kind replacement law.
- `tree_borrows/loc_controlled_laws.v:2083–2124,2201–2245`,
  `tree_borrows/step_laws/steps_prot.v:352–413,449–488` and
  `tree_borrows/step_laws/steps_unique.v:245–265,373–387,564–599`
  distinguish source-only Active restoration from the paired
  activation that changes the kind and both heap views.
- `tree_borrows/logical_state.v:141–148,320–357` and
  `tree_borrows/step_laws/steps_unique.v:373–393` fix the exact
  ensuring-access evidence and the three authority updates at activation.
- `tree_borrows/logical_state.v:15–24,141–152,320–357` and
  `tree_borrows/step_laws/steps_unique.v:245–273,319–328,583–599`
  fix the call-map payload, exclusive fragment, strong/weak interpretation,
  and source-safety and target-access premises for protected activation.
- `tree_borrows/logical_state.v:153–172`,
  `tree_borrows/trees_equal/trees_equal_base.v:65–154`,
  `tree_borrows/trees_equal/trees_equal_more_access.v:628–651`,
  `tree_borrows/trees_equal/trees_equal_preserved_by_access.v:729–750`
  and `tree_borrows/bor_semantics.v:387–404` fix the forward relation,
  the well-formedness premises of the two access laws, and the active guard.
- `tree_borrows/defs.v:31–54,112–125`,
  `tree_borrows/trees_equal/disabled_in_practice.v:18–49`,
  `tree_borrows/trees_equal/trees_equal_preserved_by_access_base.v:87–200,296–310`
  and `tree_borrows/trees_equal/trees_equal_preserved_by_access.v:169–192,420–429`
  fix the disabled-ancestor and protected-cousin witnesses and the use of
  the same ancestor and matching initialization after access.
- `simulation/lifting.v:273–290`, `simulation/closed_sim.v:35–54,629–693`,
  `simulation/slsls.v:62–90,177–178,232–235`,
  `tree_borrows/logical_state.v:799–828,1253–1289,1480–1489`
  and `tree_borrows/step_laws/steps_unique.v:375–395,583–599`
  fix the two-step lifting interface, the protected poison continuation,
  call result ownership and the open-to-closed simulation argument.
- `simulation/closed_sim.v:115–134,187–194,230–251` and
  `simulation/lifting.v:185–203,273–290` fix the nested fixpoints,
  positive source-step branch and paired primitive and base-step lifting.
- `simulation/closed_sim.v:35–54,56–72,610–624` fixes the
  alternatives per actual target successor, positive occurrence of the
  least predicate, and the target-step rule at a fixed source pool.
  Lean Iris `Iris/BI/Lib/Fixpoint.lean:16–31,62–100` supplies
  the monotone least fixpoint, unfolding and induction.
  [Pinned Lean Iris](https://github.com/hiloopai/iris-lean/blob/8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d/Iris/Iris/BI/Lib/Fixpoint.lean)
- `simulation/closed_sim.v:35–54,230–248,578–606` and
  `simulation/language.v:840–845,879–881,922–951,962–971,1019–1029`
  fix the terminal and per-successor replay quantifiers, the same-slot
  no-fork schedule, source safety transport, and decomposition at the
  last source step.

- `simulation/slsls.v:47–58,62–90,177–178,215–239,718–755`,
  `simulation/gen_log_rel.v:28–38`,
  `simulation/closed_sim.v:629–693`,
  `simulation/language.v:240–246,465–478,769–784,973–980`,
  `tree_borrows/expr_semantics.v:460–472` and
  `tree_borrows/logical_state.v:1253–1289,1480–1489`
  fix the open handoff, the source-indexed installed-body contract,
  the physical closing proof and the public result interpretation.

- `simulation/slsls.v:486–605,718–726`, `simulation/gen_log_rel.v:28–38`
  and `simulation/language.v:922–951,1019–1029` fix the bind
  invariant, the target-only versus positive source case after terminal
  replay, and the locally quantified installed-body contract.

- `simulation/slsls.v:486–605`, `simulation/language.v:198–231,375–384,491–511,847–855`
  and `tree_borrows/expr_semantics.v:460–463` fix evaluation-context
  composition, running-hole inversion, the safety lookup and terminal binding.

- `simulation/adequacy.v:111–177,191–214,237–294,311–354` and
  `logic/satisfiable.v:14–20,107–125` fix finite source schedules,
  safety, return projection and satisfaction. Lean Iris
  `Iris/Instances/UPred/Instance.lean:706–710,770–822` gives pure
  and modal soundness for the initialized fragment.
  `Iris/ProgramLogic/Adequacy.lean:39–61,119–159,304–328` fixes
  the separate WP step and finite-adequacy interfaces.
