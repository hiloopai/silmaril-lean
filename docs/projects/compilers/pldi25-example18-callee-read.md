# PLDI 2025 Example 18 public callee load

`Callee.Read.blocks_read_of_fixed_write` derives a successful, unchanged
one-byte read from an existing public store certificate. A write that
leaves the sparse tree literally intact must keep every explicit entry
it visits. At a local item that permits only an initialized Active
entry. At a foreign item the write leaves Disabled or
interior-mutable Reserved with no live protector, with the initialization flag unchanged.
Each of these cases is stable under a read. The proof also derives the
numeric tag lookup and exact ordered replay.

`Callee.Read.callee_load_match` inverts each actual target step of a
callee's named load binding in `Activation.Step`. It computes the loaded
scalar on each side, derives their relation from the public heap clause,
and checks the source step. Equality follows when the scalar relation
is equality. The full physical states and caller world remain the same,
including the sparse trees, live protectors, cleanup and store policy.
The local rank decreases across the load and the ensuing result
binding. `callee_loaded_return_match` checks the substitution at the
actual target step and consumes the related load on the source.

`Entry.Scheduled.init_call_read_f` installs an actual reader at the
literal `f` call and starts in the combined runtime at the aliased
InitCall expression. It checks the twelve entry steps, dispatch,
one-byte copy, and substitution of the loaded value into the callee's
return expression. The enclosing caller let then consumes that return
and reaches the literal post-`f` continuation. The premise permits a
public place in a separate old allocation, and the proof carries its
store certificate through local allocation and retag. The checked
example uses an auxiliary byte containing 37 and retains an existing
cousin on the referent allocation.
[Access and world theorems](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Read/Thms.lean)
[Literal entry client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Thms.lean)
[Executable checks](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Checks.lean)

## Referent and adequacy boundary

The frozen program passes supplied closure arguments to `f` and `g`,
while the fresh protected retag stays in the caller's local pointer
cell. At `f`, reading the referent through its incoming root performs
a foreign read on the protected Reserved child. That read changes the
child to conflicted Reserved. If nothing changes the protector or
permission afterward, the later local activation write fails while
that call is live. At `g` the child is Active, so the same foreign
read fails the initialized protector check. The referent is also
private at `g`, where the heaps may hold 0 and 10. The theorem uses
the independent public byte and derives its scalar relation.

The existing `Callee.Body` admits results, paired stores and anonymous
administrative lets. `Callee.Read.read_body_not_admitted` checks that the
named load binding is outside that grammar. Consequently the existing
`Callee.ProgramRel` cannot certify this installed reader at
related arguments.

The one-slot adapter admits the installed reader separately for the full
caller run. `Entry.Scheduled.Read.reader_ranked` certifies each of the four
reader reductions in `Scheduled.Step`. The rank counts dispatch, copy,
named binding and the caller's discard. Every target reduction consumes
one source reduction. The read of the separate public byte leaves both
physical states and the Reserved caller world intact.

After the discard, a closed syntax permits only the literal `g` dispatch and
its admitted substituted body. `tail_runs_iff` and `tail_safe_iff` give the
same schedules, states and reachable reducibility in the installed
`Scheduled.Step` runtime and the base `Activation.Step` runtime. The adapter
therefore transports source safety from literal InitCall to the post-`f`
activation handoff. `init_call_read_refines` then uses the aliased ranked
scheduler through activation, `g`, the late source store, publication and
call exit. Every target return matches a source return with the existing
post-exit observation.

The observation theorem is scoped to safety and returns of one no-fork slot
with one incoming structural root and retained descendants. It requires
related well-formed entry states, a fixed-write certificate for the
separate public read, admitted base `g` tables, disjoint permitted stores
and source safety at literal entry. Fair-divergence and contextual
refinement are outside this interface.
[Ranked adapter and observation theorem](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Adapter/Thms.lean)

## Readers at both call sites

The frozen caller uses the same dispatch rule for `f` and `g`. The
activation sequence takes its continuation as a parameter, so the
actual named reader can occupy the literal `g` call. At that point the
referent is Active and private, and the temporary holding the protected
pointer is still local. `active_reader_ranked` derives the two loaded
scalars from a certified one-byte place on a separate public allocation.
Each actual target step has a source match with a strictly smaller
remaining reader rank. Dispatch, copy, named substitution and discard
leave both sparse states equal to their respective inputs. This preserves
the activated permission and protector, the private pointer cell, and
the public heap.

`init_call_two_readers` checks the 24 selections from aliased InitCall
through both readers and the activation between them. Reachable source
safety supplies the actual source activation write and the existing sparse
write inversion determines the paired Active states. The reader
certificates replay through entry and activation. The continuation after
`g` has no dispatch, so its schedules and reducibility transfer to the
existing cleanup scheduler with empty tables. This yields target safety
and matches every target return with the related published state and
ended calls. The checked client uses public values 37 and 53 in distinct
allocations, and verifies the activated tag, live call, and private
pointer and referent at `g`.

This one-slot no-fork interface admits the two installed named
one-byte bodies. Each read retains its fixed-write certificate, public
view and block separation from the referent. The observation theorem here covers safety and returns. The earlier f-only theorem continues
to admit the existing finite g grammar.
[Active reader and two-call theorem](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Adapter/Thms.lean)

## Fair rounds and fixed store peers

The readers admit only the literal `f` and `g` dispatches to their installed
one-byte bodies. The rank counts dispatch as three steps for dispatch,
copy, and the named bind. The surrounding anonymous let accounts for the
discard. Each local operation and anonymous let contributes one, and
result expressions contribute zero. The syntax admits named identity
lets, the local activation and cleanup operations, and fixed peer store
scripts. Every actual `Scheduled.Step` in this syntax preserves it and
decreases the rank by exactly one, even if the heaps change between selections.

`init_call_two_readers_bounded` combines the two forced 16-step entry and
`f` prefixes with ranks 12 (target) and 16 (source) at the literal post-`f`
continuations. Consequently every finite schedule from InitCall has at most
28 target selections or 32 source selections. These bounds also hold for
runs that get stuck. For the full observation result, the earlier entry,
public-byte and activation facts give safety under source safety. The
frozen fair-round rule requires a nonempty set of active slots and selects
all of them in each round. Lean's `ScheduledRun` uses nonempty schedules
and the same coverage condition. Concatenating one more round than the
selection bound would exceed it. `init_call_two_readers_adequacy` therefore
adds fair-divergence transfer by proving the target has no infinite schedule
of nonempty rounds.

`fixed_peers_bounded` reuses the physical finite-pool `Frames`. Once slot zero
is in the admitted caller syntax, the existing `PeerRelated` store scripts
supply the syntax for all other slots. The sum of their ranks decreases on
every actual selection, with no heap or footprint independence premise
needed for this bound. The checked schedule `[1, 0, 0]` overwrites the former
`f` byte with 91, then dispatches `g` and reads 53 from a separate allocation.
The pool rank goes from 14 to 11.
[Termination and fair-divergence theorems](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Termination/Thms.lean)

## Fixed-pool readers from literal InitCall

`FinitePools.Readers.init_call_adequacy` instantiates the physical
fixed-pool scheduler with the two installed readers. It derives the
twelve entry steps and their framed endpoints, including the allocation,
function-entry retag, and both public read certificates. The source safety
premise is ordinary `PoolSafe` at the literal physical InitCall pool.

At the post-entry handoff the finite reader grammar covers every real
combined-runtime step. It excludes the three entry events and is preserved
by actual selections of both the caller and the finite store-script peers.
This gives reducibility in `Activation.Step` from safety in the larger
`Scheduled.Step` runtime. The chosen-slot replay then derives singleton
safety at the reached physical footprint. The activation write uses this
safety at its actual source redex. The call-free cleanup phases use the
same concrete suffix through publication and EndCall.

A matched peer overwrite may write the exact byte used by either reader.
It keeps the allocation, borrow tree and calls fixed, and the public
state relation supplies related values for a later load of that byte.
A previously loaded pair is held by the two expressions and survives
subsequent peer writes. The site and peer policies still require
separation from the caller referent, the peer's separation from the
fresh local allocation, and pairwise block separation between peer
footprints. Each peer byte must have the existing unprotected fixed-write
permit. The read sites remain separately certified one-byte public places.
The two installed reader bodies and finite store scripts are the admitted
callee and peer grammar.

The checked three-slot client selects the caller for entry, dispatches
`f`, writes 20 to the same public byte from a peer, and loads 20 at slot
zero. Given source safety in that fixture, the sum rank supplies an
actual target completion from the loaded binding. The physical scheduler
matches the full schedule with a source return of the empty value.
[Reader-aware fixed-pool theorems](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Thms.lean)

## Frozen anchors

Paths are relative to `coq_artifact/simuliris/theories/`. The ZIP has
SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,94–136`
  places the public-input Reserved call before the unequal protected writes,
  and the Active call before the source's zero store and publication.
- `tree_borrows/bor_semantics.v:330–376,395–402,448–466,890–905`
  specifies the foreign-read conflicts, live-call protector test and
  `CopyIS`. `tree_borrows/expr_semantics.v:489–493` gives `CopyBS`.
- `tree_borrows/expr_semantics.v:86,460–472` supplies argument substitution,
  `LetPS` and `CallPS` for the named reader and its caller.
- `tree_borrows/logical_state.v:142–172` supplies the public heap scalar
  relation and the private Active exception.
- `tree_borrows/step_laws/steps_read_write_simple.v:87–151` matches a
  public copy using actual reads, shared heap domains and the permission
  relation. The checked fixed-write class derives those accesses by
  computing the sparse fixed point.
- `simulation/language.v:506–521` and `simulation/fairness.v:202–207` define
  indexed finite pool schedules and the fair rounds used by the bound.
