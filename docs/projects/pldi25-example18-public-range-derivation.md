# Deriving the public range of a Sparse copy

`Copy.public_range_of_read` derives `PublicRange` from the actual
successful target borrow read, the accessing tag's authoritative
public kind, and the existing target view interpretation. It rules
out each represented kind that can contribute a projected private
heaplet.

- The successful borrow read identifies a present accessing tag.
  A represented local view has singleton-root control, so its
  numeric tag must be the accessing tag. The authoritative public
  kind rules out that local kind.
- A represented Active view supplies an initialized Active item, a
  physically live protector, and `WriteShape`. A foreign read at
  that item would produce initialized Disabled and fail the
  protector guard. The same path forces the same numeric tag,
  again ruled out by the public kind. For a strict descendant, the
  selected tree's `HasImmediateChildren` premise supplies an
  immediate child on the access path. The Active view's shape
  makes that child Disabled, so its local read fails.

The second case applies to any represented Active view on the
range. In Lean the stronger physical liveness premise is already
part of `TagView.Mixed.ActiveControl`. Thus the proof does not need
to invert the path-based call projection or strengthen the definition
of `privateAt`. A projected Active private witness still carries
its represented Active view and owner in the usual way. The
theorem uses only the view part once it has that witness.

The immediate-child witness is an explicit invariant of the old
selected allocation. Metadata that only identifies the final
numeric tag would allow layouts that skip an intermediate child.
The frozen proof obtains the witness from well-formed ancestry.
This is the same local shape used by the Sparse protected write
rules. Neither a complete state-WF proof nor a post-interpretation
is a premise of the exclusion theorem.

`Copy.match_freezing_public` checks authoritative kind agreement
using the persistent public tag fragment from the Iris pointer
relation. It derives the range classification and restores
`WithPublicHeap` at the physical successors through the existing
freezing matcher. `ReadViewSupport` retains the orthogonal
touched-view restoration conditions from #7376. Reserved views
stay outside the range, and represented read offsets use the
local Active-implies-initialized condition. The other copy
premises include independent source reducibility and the admitted
directional `UpdatingEntries`.

The checked `Copy.Example.copy_freezes_child` reads offsets zero
and one while freezing the target child at offset zero. It
preserves the represented public control at offsets one and
two and the public observation at block two. Block three holds a
represented private local root. Its target byte is 55 and its
source byte is 66. The proof retains the full local tag fragment
and both full heap-view fragments and extracts local-root control
on both copies' successors from the restored interpretation.

## Physical well-formedness after copy

`Source.copy_preserves_wf` takes input `Source.StateWF` and an
actual successful `Sparse.State.copy`. Its conclusion includes
every field of `Source.StateWF` at that successor. It also
covers zero-size copies, whose physical state is unchanged.

- `Sparse.State.copy_preserves_valid` supplies byte/block
  domain agreement, finite support, unique tags and realized
  ancestry, tag and call freshness, valid defaults, explicit
  lazy-permission well-formedness, and permission reachability.
  `Source.effective_wf` also covers absent entries because the
  default cannot be Active.
- The successful heap scan proves every touched root byte is
  allocated. The input root invariant therefore supplies an
  explicit initialized Active entry. Realized ancestry makes
  the root read local, so that entry survives. Unselected
  blocks and uncovered entries are unchanged.
- An initialized child either was initialized already or was
  read locally. In the latter case its ancestors are local too
  and initialize. An Active successor was already Active and
  was read locally, so the old Active parent remains Active.
- Reads of valid entries never introduce Disabled. If a child
  first becomes initialized by a local read, the same access is
  local to its parent and cannot succeed at a Disabled parent.
- If the second cousin remains Active, it was read locally.
  The first cousin must have been read from the foreign side,
  since two prefixes of the access path are comparable. For a
  foreign read the successor's Active-or-protected-initialized
  condition implies the old one, including the case where an
  old Active entry freezes.

`Copy.match_freezing_public_wf` uses this rule for the actual
target successor and transports source WF by the established
source-state equality. Target WF supplies both the initialized
clause of `ReadViewSupport` and the immediate-child witnesses for
private-range exclusion. The Reserved case below discharges the
remaining view exclusion from the directional matching premises.
Source reducibility, `Materialized` and `UpdatingEntries` remain
premises of directional matching.
The physical WF lemma itself is independent of those premises.

The existing freezing client now checks both pre-states and
returns both post-state WFs alongside the physical steps,
related results, and its public and private frames.

## Touched Reserved views

The frozen read-control law preserves public, unique, and local
views. For a live Reserved view its unique clause permits either
conflict bit, non-Disabled ancestors, Disabled immediate
children, and no initialized Active cousin. The call-set clause
separately checks the live call, matching protector strength and
non-Disabled initialized access. Frozen `priv_loc` includes local
and owned Active views. A represented Reserved byte can be
public even when its call table contains a strong ensuring-access
entry.

Lean's `TagView.Mixed.ReservedControl` describes the
activation-ready case. It requires `Reserved false` and Active
ancestors. `Copy.read_distinct_conflicts_reserved` establishes the
precise obstruction at an actual read step. A distinct access
tag cannot touch the writer from the local side. A strict
descendant would have to read through its immediate child,
which the old view makes Disabled. The public accessing tag
and Reserved view have distinct numeric tags by authoritative
kind lookup. A successful foreign read of the live initialized
writer changes it to `Reserved true`, so the activation-ready
clause fails at the same physical lookup.

`Copy.read_reserved_inside` restores `ReadReservedControl`, the
live physical Reserved read slice, from either old conflict bit
and input `StateWF`. The read preserves initialized Reserved,
never newly disables an old well-formed ancestor, keeps any
immediate Disabled child Disabled and cannot make a cousin
Active. Effective-permission WF converts a lazy old cousin into
the non-Active case. `Copy.read_calls` independently preserves
represented ensuring-access entries. This slice uses a live
physical protector. It leaves the general frozen
`bor_state_pre` implication and other unique kinds separate.

`Copy.updating_read_excludes_reserved` remains the proof for
the activation-ready world. Its `UpdatingEntries` uses the
default stable and freezing arms. An unconflicted Reserved
target has to be stable in that fragment.
`match_freezing_public_wf` derives this exclusion from the
entries and the old view, with no caller footprint premise.

`Copy.Example.copy_conflicts_represented_reserved` copies
through the installed prologue's public root. That physical
successor keeps WF and the strong call entry and satisfies
the read slice. The conflicted writer fails the
activation-ready clause.

## Directional matching of the conflict

The forward relation takes the source tree on the left and the
target on the right. Frozen `one_sided_sim_res_confl` relates
`Reserved ResConflicted` to `Reserved ResActivable` for a live
protector. The directional constructor of `perm_eq_up_to_C`
keeps the initialization status equal. Lean's
`OneSidedSim.conflicted` and `PermEqUpTo.directional` already
represent this pair in `SparseTreeEqual`. The symmetric
pseudo-conflict, disabled-parent, and frozen-parent witnesses
are unnecessary for this case.

`Copy.reserved_conflict_entry` establishes that entry relation
and computes both successful physical reads. At a foreign
access, the initialized source stays `Reserved true` and the
initialized target changes from `Reserved false` to
`Reserved true`. The touched entries become reflexively
related. The range theorem still requires `Materialized` on
the source and explicit target `UpdatingEntries`. The new
conflict arm is enabled for the read rule. Shared paths and
protector descriptors come from the old `SparseTreeEqual`;
the composite supplies common live calls. Untouched offsets
retain their original directional witnesses.

`WithReadPublicHeap` uses the same program tables, directional
state relation, call and tag authorities, heap-view authorities,
public-call registry, taint and public heap. Its Reserved
projection uses `ReadReservedControl`. The other tag clauses
keep their existing control. Outside the actual range, the
read carries the original projected permissions. Inside the
range, the public-tag rule excludes the represented local and
Active cases and restores public and Reserved views using
input WF. The default interpretation used by protected
writers still requires `TagView.Mixed.ReservedControl`.

`Copy.match_public_read_wf` takes independent source
reducibility and an actual target primitive step. It restores
the read interpretation at both physical successors and
returns their WF, pointwise scalar resources and its Iris
frame. `Copy.Example.match_conflicts_represented_reserved`
uses the prologue and its physical read successor as unequal
inputs. Both literal copies return poison and converge at the
conflicted writer. The full strong call fragment passes through
as a linear frame and agrees with the restored physical
protector at both endpoints.

## Preserve the full directional relation through two reads

`Copy.read_permission_relation` restores every constructor of
`PermEqUpTo` for two actual successful projected reads. Source
and target use the same access path, per-entry protector
descriptor, and live call list. Equality, inactive Reserved
pairs and one-sided simulation reduce to the read table and
the common initialization update. The witness cases use the
following physical facts.

- A live, initialized and non-Disabled cousin remains initialized
  and non-Disabled after a successful read. This restores a
  pseudo-conflict witness when the reservation remains activable.
- A live initialized Active witness can survive the read only
  from its local side. Both the witness and a cousin cannot
  be on the local access path because two prefixes of that path
  are comparable. The observed cousin therefore stays lazy,
  and a read preserves its non-interior-mutable class. This
  restores the pseudo-disabled witness.
- A Disabled-in-practice ancestor cannot be read locally.
  Its Disabled or lazy pseudo-disabled evidence survives.
  Any local read of a descendant would also be local to
  that ancestor, so the compared entries retain their old
  initialization statuses.
- A frozen ancestor retains its initialized Frozen entry and its
  path. Reserved entries below it can still use the frozen-parent
  constructor regardless of the resulting conflict bits.

Unlike the frozen lemma for arbitrary access kinds, this
read-only proof obtains those facts solely from success of the
two reads and the old witnesses. Input `StateWF` is used
separately in the public matcher to restore physical WF and
classify or transport represented views.

`Copy.read_range_preserves_relation` inverts the actual
Sparse range updates. The old tree relation aligns all
numeric tag paths and protector descriptors, so both lookups
select the same access path. Projecting each covered byte gives
the actual pointwise list reads. At uncovered offsets the old
projected trees survive exactly, and the block-map theorem
retains every unselected allocation. The proofs use the old
relation directly, with no source materialization or
`UpdatingEntries` premise.

`Copy.match_public_read_preserved_wf` consumes independent
source reducibility and an actual target primitive step.
It uses both physical reads to update the borrow relation,
Reserved and public views, strong call entries, and the
source taint evidence. The same Iris authorities, program
tables, public-call registry, public-heap observations, and
arbitrary frame are carried to the actual endpoints. Zero-size
copies use the physical identity rule. The supported read mode
still requires input `StateWF` and public pointer ownership.
The existence rule below supplies the target step for this matcher.

`Copy.Example.match_changes_represented_source` reads the
public root on both sides while both protected reservations
are unconflicted. The selected source block changes, and both
physical successors carry the conflicted reservation, WF,
related poison results, and the framed full strong call token.
The asymmetric prologue/read-successor example also uses the
new matcher.

## Derive target read existence from source success

The frozen public-copy proof first uses `pool_safe_implies`
to obtain the source heap scan and borrow access. It obtains
target tag membership from the old relation and target heap
scan existence from heap-domain equality.
`trees_equal_allows_more_access` gives the target borrow
access. `trees_equal_preserved_by_access` then relates the two
physical successors. The frozen restriction on relation
direction applies to writes. The read-existence theorem
accepts either direction of the relation while transferring
from the first tree's success to the second tree.

`Copy.read_permission_exists` checks every current
`PermEqUpTo` constructor with a common path, protector and
live-call list. Equality reuses the successful check.
Reserved entries are readable for either conflict bit, so
the pseudo-conflict, post-protector and frozen-parent cases
need no witness for access existence. Both one-sided pairs
are readable under their protector conditions. A
pseudo-disabled source entry forces a foreign read by its
Disabled check or its live Active cousin witness. The related
target is lazy, and a foreign read of a lazy entry succeeds.

For Disabled-in-practice ancestors, source success forces
the access to be foreign there and at the observed descendant.
An unprotected target succeeds. At a live target descendant,
initialization would force the target witness to be
initialized and non-Disabled. The two alternatives for that
witness are initialized Disabled and lazy pseudo-disabled.
The target descendant therefore stays lazy. This is where
the target's `moreInit` and `protectedParents` are used.
`Copy.Example.related_read_without_protected_parents`
exhibits rooted trees with equal paths and live protectors
where a shared Disabled ancestor still permits a directional
pair. The source read succeeds at its Frozen descendant.
The target rejects the foreign read at an initialized
Disabled descendant protected by the same live call.

`Copy.read_range_exists` projects the actual source read
at each covered offset. Shared metadata gives the same
numeric access tag, path and protector descriptors. Unique
numeric tags identify the projected parent or self for the
target WF clauses. The proof uses general selected paths.
`Copy.copy_exists` adds the scan through the actual target
heap using `StateRel.heapDomain`. The root/heap agreement
field of `StateWF` has no separate role in access transfer.
Zero-size copies use the identity rule.

`Copy.public_copy_reducible` obtains the target primitive
copy from the pre-world, related public pointer, target WF
and independent source reducibility. It returns the pre-world
and frame for `match_public_read_from_source`, which feeds
the derived step into the successor matcher. The Reserved
clients now use that composition. The source-changing client
returns both actual changed successors, both WFs, the
related scalars and the full strong call frame. The source
premise is reducibility at the copy redex.

## Frozen anchors

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/loc_controlled_laws.v:1186–1215` opens the
  represented witness and its control under a successful access,
  heap and call-set agreement, old WF, location in range, and
  the authoritative public accessing tag. The Active branch
  opens the frozen call-set interpretation to get a live physical
  protector. Lines 1216–1265 use initialized Active, physical
  rejection on a foreign access, and the immediate-path witness
  for a descendant access.
- `tree_borrows/step_laws/steps_read_write_simple.v:193–213`
  applies that exclusion at each actual target heap lookup to
  obtain the resource-valued public byte assertion and the
  actual related scalar results.

- `tree_borrows/defs.v:12–27,35–49,85–125` defines local
  item validity, the inter-item laws, root/heap agreement and
  the fields of physical state WF.
- `tree_borrows/steps_wf.v:30–51,1763–1811` proves effective
  permission WF, restoration after an access and the positive
  and zero read cases. `step_laws/steps_read_write_simple.v:181–184`
  uses physical WF restoration for the source and target.
- `tree_borrows/loc_controlled_laws.v:722–736,782–925` uses
  the actual covered access, preserving unique and local
  views. The Reserved branch is within the unique case.
- `tree_borrows/logical_state.v:147–152,323–349,402–449`
  gives the private domain, ensuring-access checks and
  conditional control, including both Reserved conflict bits.
- `tree_borrows/bor_semantics.v:340–367,452–463` computes
  the foreign Reserved conflict and the protector guard.
- `tree_borrows/trees_equal/trees_equal_base.v:68–81,131–143`
  gives the forward live Reserved pair, equal initialization,
  and the common protector descriptor.
- `tree_borrows/trees_equal/trees_equal_preserved_by_access.v:526–556`
  restores asymmetric entries at covered offsets using each
  physical update and preserves the old directional witness
  outside the range.
- `tree_borrows/step_laws/steps_read_write_simple.v:96–104,122–150`
  uses source safety and WF to obtain a source read and transfer
  access to the target, inverts the actual target step, and frames
  both installed programs and the same ownership authorities.
- `tree_borrows/trees_equal/trees_equal_preserved_by_access.v:19–74,169–205,206–555`
  transports the pseudo-conflict witness and handles the seven
  pointwise permission cases for physical accesses.
  Lines 558–610 and 729–760 lift item preservation through tree
  and block lookups.
- `tree_borrows/trees_equal/trees_equal_more_access.v:628–653`
  gives the access-existence transfer used after the source
  safety argument in the frozen public copy. The Lean matcher
  here takes the actual successful target step as input.
- `tree_borrows/trees_equal/trees_equal_more_access.v:120–171,216–410`
  gives the pseudo-disabled and Disabled-in-practice
  access-existence arguments and the recipient parent conditions.
  Lines 411–475 give the frozen-parent and one-sided read cases.
- `tree_borrows/step_laws/steps_read_write_simple.v:96–104,122–140`
  orders source safety, target access and heap scan existence,
  and successor preservation.

Language-level source safety beyond the copy head, general private
tag control, writes, EndCall, full `state_interp`, and adequacy
remain separate obligations.

## Recover the head read from the selected pool

The frozen anchors below refer to the same [artifact](https://zenodo.org/records/15002703)
with archive SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.

- `simulation/language.v:847` and `:890` project safety first to
  the selected thread and then through its evaluation context.
  `simulation/lifting.v:95` combines them as `pool_safe_implies`.
  `tree_borrows/step_laws/steps_read_write_simple.v:87–216` uses
  this at the source copy to obtain the heap scan and borrow read.
  It derives target reducibility, handles every actual target head
  successor, restores the interpretation, and supplies the related
  returned lists to the continuation.
- `simulation/lifting.v:273–292` supplies the source thread lookup and
  pool safety when opening the interpretation. Its updated pool
  replaces the selected slot with the filled source reduct and
  appends the spawned threads. The copy branch has an empty spawn
  list. `simulation/closed_sim.v:35–55,427–438` gives the closed
  step interface and binds the simulation of filled results as its
  postcondition. `simulation/slsls.v:502` gives the corresponding
  expression bind rule.

`Copy.Selected.head_of_safe` uses `Concurrent.PoolSafe` at the
actual filled source pool. `Frame.safe_unfilled` projects safety
through a stack of runtime let RHSs by inversion. The empty schedule
and selected lookup then give a physical selection of the hole. `Callee.prim_iff` identifies the
physical head relation of `Activation.Step`, and
`Source.prim_step_copy_iff` identifies the actual read, values and
empty spawn list. The selected slot may be anywhere in the pool.

`Copy.Selected.reducible` lifts the derived target copy from
`public_copy_reducible` through the target's own frame stack.
`Copy.Selected.match_selected` inverts the supplied actual target
selection and uses `match_public_read_preserved_wf`. Its source
witness is replugged at the same slot in the actual source pool. The
postcondition records both physical states' WF, the same read-mode
composite indexed by these states and the tables that define the
runtime step relations, the pointwise Iris scalar relation, and the
original frame. These assertions also support
`Copy.Selected.guarded_copy`. Its `Guarded.Select` branch handles
every actual target selection, and the positive source selection
feeds the same-phase, same-slot continuation under `later`.
Prefixing the matched step derives safety of the source successor.
The continuation receives the actual related results before it
establishes the guarded judgment at the original postcondition.

`Copy.Example.contextual_copy` checks the protected-root read in
slot one of a two-slot pool. The source pool safety proof covers
every reachable pool. Target progress comes from the contextual
rule. The next physical selection substitutes the actual copied
value into the named let body and returns it. The parked slot,
changed reservation, composite interpretation, and live full
call fragment are observable at the corresponding endpoints.

This layer covers no-fork `Activation.Step` after initialization,
under runtime let-RHS stacks. Entry uses `Entry.Scheduled.Step`,
which also admits initialization and allocation. Connecting a
larger entry schedule requires simulation rules for those selections
and their resource handoffs. The copy rule uses the supported
read-mode interpretation and leaves general writes, EndCall,
arbitrary contexts and interference, full frozen `state_interp`,
and whole-program adequacy open.

## Protected write followed by public copy in one world

These anchors use the same frozen archive and SHA-256 as above.

- `tree_borrows/step_laws/steps_unique.v:245,583` supplies the physical
  activation rule with the unique tag, both full view fragments, and an
  ensuring-access entry in the full call fragment. Its continuation receives
  Active ownership and the same call fragment. The protected store itself
  can write different values. `tree_borrows/steps_wf.v:1941` restores WF
  after the actual write.
- `tree_borrows/step_laws/steps_opt.v:33` supplies the logical publication
  boundary. The published bytes need a value relation. Logical permission
  to observe the tag is independent of physically closing the call.
  `tree_borrows/logical_state.v:145,165,342,579,749,1253` pins the public
  heap, projected state, call map, tag views, source taint and scalar
  obligations. `simulation/closed_sim.v:35–55,427` and
  `tree_borrows/step_laws/steps_read_write_simple.v:87` pin the selected,
  guarded context and copy interfaces.

The existing installed writer and call-closing proofs use a strict
Reserved view with a full call fragment. The read-mode composite
allows a live conflicted Reserved view. `WriteCopy.as_read` transports
the strict interpretation to that read mode at the same names and
physical states. The store still opens the strict interpretation.

`WriteCopy.publish_after_store` consumes the updated Active world from
the actual paired literal store. It reindexes the public-call and
source taint interpretations using the actual store steps, and
preserves the immutable installed tables. Publication uses the
owned relation on the written bytes and supplies the persistent public
tag and byte resources. The original #7415 projection emptied the call
payload. The current handoff retains its full strong entries. Outside the single written byte, both heaps
are unchanged. The singleton represented writer cannot justify any
other private location, so the old public heap covers those locations
after the update. The same authority names delimit the entire handoff.

`Copy.Selected.guarded_copy_with` opens and closes the copy interface
inside a phase-indexed world. The continuation receives both actual
selections along with the related byte lists at the replugged successors.
`WriteCopy.Example.initialized_sequence` supplies one initialized
Iris input and a single guarded proof from the installed call. The
callee writes the integer 0 to the protected byte, publishes it, and
takes a physical copy through the published writer tag under a named
let. The fixed two-tag activation has a checked post-store WF proof,
and the contextual copy restores WF at both selected successors. The
physical call and its nonempty logical fragment remain live through
that copy.

This client starts from the initialized no-fork pool. Its read of the
actual written byte uses agreeing stores because publication requires
related scalars.

## Close the published writer after the actual copy

- `tree_borrows/step_laws/steps_opt.v:25–40,56–57` keeps
  `EnsuringAccess Strongly` entries on publication. The updated
  `WriteCopy.publish_after_store` uses the retaining publication rule.
  It deletes the two full writer views and exposes a related public
  scalar, with the same nonempty call payload.
- `tree_borrows/step_laws/steps_refl_endcall.v:25–94` takes the full
  empty fragment for the owned rule. Its private-location argument
  specifically uses emptiness to rule out a witness backed by the
  ending call. `:98–148` uses `pub_cid_endcall` for a registered
  public call. The #7335 Lean rule follows that route. In this
  client the whole represented heaplet maps have been removed by
  publication, so there is already a public resource for every
  allocated byte. The ending logical table has the singleton call
  entry. Deleting it needs neither private-witness reclassification
  nor transport of other represented protection entries.
- `tree_borrows/bor_semantics.v:839–878,970–977` applies the
  initialized-protector snapshot using the old call set before
  removing the selected ID. `tree_borrows/tag_protected_laws.v:298`
  restores the call interpretation across this removal in the
  frozen model. `tree_borrows/steps_wf.v:2618–2688` gives the
  full frozen close WF law. The Lean theorem admits block-stable
  snapshots and proves its post-WF by weakening protector liveness
  with the explicit blocks and heap unchanged.

`WriteCopy.end_published_call` uses the directional activated-exit
matcher for target progress and matches every actual target close with
a source close. It consumes the full fragment to delete
the same authoritative entry. It retains both freshness counters,
derives dead and issued evidence from the actual removals and input WF,
and restores the public heap, registry, source taint and both physical
WFs at the successor states. The installed tables and arbitrary
Iris frame pass through that update.

In the initialized example, the actual copy supplies the scalar
bound by the named let. The next selected physical EndCall processes
a nonempty initialized snapshot on both sides. Its one implicit write
preserves the explicit entries. The call ID is then removed and the
anonymous binding discards the close's poison, returning the copied 0.
The guarded postcondition retains that related result and the caller's
public-root fragment. The ending call's full strong fragment is
consumed at the close.

The close bridge requires empty represented view maps, one logical
call entry and a covering activated snapshot with stable physical
blocks on both sides. Arbitrary EndCall, general write WF, interference,
full frozen `state_interp` and whole-program adequacy remain open.
