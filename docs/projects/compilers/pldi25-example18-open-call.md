# PLDI 2025 Example 18 open-call framing

`Example18.OpenCall.resume_f_then_g` composes the calls to `f` and `g` at their
frozen continuation sites. It yields positive single-slot runs to the pending
source-only store and target cleanup, the forward `StateRel`, source
well-formedness, and the exact source `ActivatedRetag` at the return from
`g`. The optimized expression is the target.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Thms.lean)

## Frozen sources

All paths are relative to `coq_artifact/simuliris/theories/`. The ZIP has
SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,77–127`
  gives the continuation expressions. The proof retains the local pointer
  heaplets and call token across both `sim_call` uses (94–97, 112–114), changes
  the unique tag to Active with `sim_write_activate_protected` (99–110), then
  runs the source-only store (116–124). `examples/lib.v:7–21` and
  `notation.v:43` give the one-scalar pointer cell and the copy in the dereference.
- `tree_borrows/expr_semantics.v:84–86,460–472,498–504` gives argument
  substitution, the state-preserving `LetPS` and `CallPS`, and `WriteBS`.
  `tree_borrows/bor_semantics.v:918–927` gives `WriteIS` and
  `tree_borrows/lang.v:364–373` composes the heap and borrow steps.
- `tree_borrows/logical_state.v:141–172,320–349,421–449,579–591,798–828`
  gives public and private locations, full call-token ownership, the
  implication from logical entries to operational protection, and the
  authoritative tag, heaplet and state interpretations. The pure
  `Frame` retains the singleton logical entry and a separate runtime
  witness with the strong protector and its initialized footprint. An empty
  token can supply liveness at cleanup while its runtime protector still
  schedules an access.
- `tree_borrows/step_laws/steps_refl.v:287–293` supplies the related
  arguments and related returned results in `sim_call`.
  `simulation/closed_sim.v:629–693` derives source lookup from safety of the
  filled context and obtains the target body and its logical simulation
  from `prog_rel`, `progs_are` and `ext_rel`.

## Checked fragment

`resume_call` takes the two concrete table lookups and a `PublicRun` for
the substituted bodies. The certificate enumerates paired head reductions
under the respective evaluation contexts and relates their final results.
Allowed heads are pure calls and lets, and successful one-byte stores
to a common allocated location outside the caller's private heaplets and
protected scalar. The paired stores supply a scalar relation on the new
values and use `ProtectedWrite.write` on each side. The successful access
must leave the borrow tree literally unchanged on that side. The check
exercises a substituted body that changes a public byte from 1 to 7 at a
negative offset.

The proof derives the public relation at each changed byte, transports the
rest of the public/private heap evidence, and verifies source
well-formedness using the unchanged heap domain and borrow trees.
`PreservesCaller` records those domain and tree equations on both sides and
the exact retained heaplet values. Pure table dispatch begins each positive
run. The final anonymous let discards the related result and exposes the
caller expression. `continuation_in_pool` lifts such runs at one index in
fixed-length pools, carries peer evidence, and takes the selected pair's
continuation evidence.

## Literal activation and the suffix boundary

`Activation.activate_after_f` gives four primitive steps on each side.
`Copy` from the local singleton cell reads the saved pointer and leaves the
borrow map unchanged. `DerefPS` produces the one-scalar place. The target
writes 0 and the source writes 10. The final `LetPS` discards poison and
reaches the call to `g`. These are the writes at lines 22–23, 43–45 and
99–110 of the frozen example. The second source write of 0 is after `g`.
[Activation theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Activation/Thms.lean)

The rule anchors are `tree_borrows/expr_semantics.v:458–463,489–491,498–504`
(`DerefPS`, `LetPS`, `CopyBS`, `WriteBS`),
`tree_borrows/bor_semantics.v:363–381,448–468,780–798,890–898,918–926`
(permission transitions, strong mutable function-entry retag, `CopyIS`
and `WriteIS`), and `tree_borrows/lang.v:364–373`
(`HeadPureS`, `HeadImpureS`). The local copy uses the singleton instance of
`tree_borrows/tree_access_laws.v:734–771` and
`tree_borrows/step_laws/steps_local.v:28–101`. The protected activation and
its ownership update use `tree_borrows/step_laws/steps_unique.v:319–359,373–425,583–599`.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

The supplied `Activation.Site` describes a scalar allocation whose ordered
tree has its root and the one strong protected retag. It also supplies the
separate local pointer cell and allocated external byte. Sparse entries at
other offsets and other allocations remain arbitrary subject to the input
invariants. The two-item shape is an explicit restriction of this port.
The source root's explicit Active entry follows from well-formedness and
allocation. The source retag's initialized Reserved entry comes from the
caller frame. The input forward relation gives the target's matching
entries. There is no cousin to make the reservation pseudo-conflicted,
and the live call excludes the expired-protector case. The paired writes
compute the one-entry permission update in the actual sparse access
function. This preserves initialization and protector metadata, so the
initialized call footprint follows from the pre-write footprint. The pure
heaplet view gains the unique Active byte under the existing singleton
ensuring-access token, which accounts for the unequal heap values.

`Activation.resume_f_then_g` transports the site through `f` using
`PreservesCaller`, instantiates the activation premise of
`OpenCall.resume_f_then_g` with the derived step pair and Active frame, and
carries `ProtectedScalar`, `LocalCleanup`, the target zero, and
`ActivatedRetag` through `g`. The initial retag shape and caller frame,
both table lookups, and the two `PublicRun` certificates remain premises.
The combined leaf reuses #6271's `AfterGStep` and the activation copy and
dereference use its `LoadHead`. The existing `after_g_to_suffix` exposes
`writeThenFree` and `freeThenExit` and gives the numeric tag equality for
#6262's `post_g_suffix`. The activation theorem produces that handoff's
state premises. `after_g_to_step` embeds both the load and literal suffix
reductions. [Post-`g` load proof](pldi25-example18-after-g.md)
[#6271](https://github.com/hiloopai/silmaril-lean/pull/6271)
[Store and cleanup proof](pldi25-example18-endcall.md)
[#6253](https://github.com/hiloopai/silmaril-lean/pull/6253)
[#6262](https://github.com/hiloopai/silmaril-lean/pull/6262)

## Scheduler premise

The call result is a finite run of one selected slot on each side with
no intervening peer steps or forks. General related callees still require
the ghost frame across each admissible target reduction or schedule from
`open_to_closed_call`, including changes to the interpreted call map,
tag permissions and private heaplets. To invoke `LocalSimulation.schedulerAdequacy`,
the closed evidence must supply source pool safety, the ranked local match
and progress obligations for every selected target step, and
`FramedFinish` for a source-only completion. Dynamic pools and the Iris
satisfiability extraction to `ctx_ref` remain separate obligations.
[Scheduler adequacy note](pldi25-scheduler-adequacy.md)
[#6249](https://github.com/hiloopai/silmaril-lean/pull/6249)

## Explicit child scope inside a certified body

`Callee.Read.Scoped.open_and_bind` uses physical `Entry.Scheduled.Step` to
open a fresh child call and bind its ID before dispatching `h`.
`dispatch` uses the child table certificate and the actual argument
substitution. `body_step` matches every physical target step of the
certified flat child body. The invariant pairs the parent's world with an
empty child owner token and the absence of any runtime protector naming
that child on either side. Freshness follows from state well-formedness.
Fixed-tree public reads and writes preserve the empty footprint, and
matched public writes preserve the read certificates, including at the
written byte.

`explicit_child_close` inverts every physical target `EndCall` and matches
it on the source. The checked exit snapshot has no accesses at any byte.
The runtime removes the live call ID, and erasing the empty child token
recovers the original owner map. `bind_child_return` and `close_and_resume`
give the two let boundaries around the close, with the original parent
world and the related return values. Stable peer permits survive open and
close. The fixed two-slot check starts from literal aliased entry, runs
`h` to store 57, runs a recursive peer cycle writing 20, then reads back
57, closes the child and resumes the parent.
[Scoped theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Read/Body/Scoped/Thms.lean)
[Concrete pool check](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The rule anchors are `tree_borrows/expr_semantics.v:85–86,460–488`,
`tree_borrows/bor_semantics.v:965–977` and
`tree_borrows/step_laws/steps_refl_endcall.v:25–94`. The frozen
`sim_endcall_own` uses an empty logical token and still runs the general
operational access fold. This fragment derives the empty operational
footprint for child bodies without retags. A child that installs
protectors requires matching the resulting implicit accesses. The
fixed-pool caller progress and safety projection still use
`Activation.Step`, which has no reduction at the physical child
`InitCall`. A fixed-pool adequacy lift needs caller progress and ranked
matching in `Scheduled.Step` for the explicit scope phases.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

## Fixed-pool adequacy for the scoped f

`FinitePools.Readers.Loop.Scoped.init_call_adequacy` starts from the
literal aliased `InitCall` in each original fixed pool. It derives the
twelve-step entry frame and takes source `PoolSafe` for the physical
`Scheduled.Step` relation at that same entry. The child is the entire
substituted body of `f`. It opens one scope, calls the flat certified
`h` with a related scalar, and closes before returning. The `g`
certificate permits a flat read/store body or a pair of empty returns.

Each actual scoped caller step has a unique successor and exactly one
matched source selection. The open phase carries the actual child world
and the parent's Reserved frame at the state obtained by closing the
empty child. This projection keeps the advanced call counter. Both
frames survive permitted peer writes, including writes to read sites.
Callee store blocks are separate from peer footprints under the fixed
pool policy. The proof reuses the aliased activation and publication
steps once `f` returns.

`match_fair_rounds` reuses the fixed-pool round alignment. Each actual
peer selection advances the source, and the adapter checks a rank
decrease only when a target selection is omitted from the source
schedule. The client replays #6525's two-slot interleaving through the
universal match, with the same programs, including the empty `g`.
The finite scopes still exclude retags inside the child.
[Scoped adequacy theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Thms.lean)

The pinned round condition is `simulation/fairness.v:202–207`. The
scope rules are `tree_borrows/expr_semantics.v:460–488` and
`tree_borrows/bor_semantics.v:965–977`. The Example 18 proof uses the
open-call relation at `mutable_reorder_write_up_activated_paper.v:94–114`.
This theorem uses the stated fixed-pool certificates at those boundaries.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

## An explicit child with one initialized Reserved protector

`Callee.Read.Scoped.Protected.open_child` opens a fresh child with an
empty owner token. `acquire` then proves the literal mutable
function-entry retag of a common allocated public root. The child
allocation is separate from the parent's referent and pointer cell,
and certified stores and peer footprints use other blocks. The retag
inserts the fresh path `[old, nextTag]`, performs its initializing read,
and records the one-byte strong protector in the runtime and the
singleton payload in the owner map. The whole-state relation and
parent frame extend across the reborrow.

`match_peer` inverts an actual certified peer transition while the
child is live. It retains the Reserved snapshot, the parent world,
and the peer's permits. The snapshot at close contains one implicit
read, which leaves the Active root and Reserved child entries equal
to their pre-close entries. `close` runs that covering plan and
inverts any actual target close. The live child ID is removed, which
makes its strong protector inactive. The tree retains the child item
and its historical protector ID. The public relation at the protected
byte justifies restoring the parent owner map after erasing the child
payload.

The literal two-slot check selects `h` and runs the existing recursive
peer on a separate byte after the retag. It then binds the fresh pointer
result, closes the child, and resumes the original parent.
`resume_reserved` recovers the parent cleanup cell and cousin trees
at the checked post-close states. The ranked adapter still needs a
phase for the nonempty child payload and transport of its admitted
read sites into the resumed caller. The existing empty-scope phase
requires the absence of a runtime child protector.
[Protected scope theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Read/Body/Scoped/Protected/Thms.lean)
[Concrete pool check](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The pinned retag anchors are `tree_borrows/expr_semantics.v:529–533`,
`tree_borrows/tree.v:141–151`, and `tree_borrows/bor_semantics.v:780–809,934–946`.
The close calculation uses `bor_semantics.v:381–389,480–500,839–878,965–977`
and `expr_semantics.v:480–488`. The frozen `sim_endcall_own` takes an empty
logical payload. The model-local close uses the independently checked
public relation for its singleton protected byte.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
