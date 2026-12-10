# Cerberus BMC: ranked read to scoped producer

`Generic.GuardJoin` connects the checked ranked-chain preexecution to
`Producer.Scoped.buildFromRead` for the same accepted typed spine, at any
admitted prefix length. It does not change the signed-parameter lane.

## Shared interfaces

- The occurrence key is `(owner, effect-child path)`. Allocation at the
  initializer's Create path is generic ID `0`. Local rank zero is the
  explicit initializer store and has generic ID `1`. Remaining ranks
  use `rank + 1` and the checked typed reader/prefix paths. These paths
  include both store arms, including the inactive one. `inputs` resolves
  reader emissions by applying the supplied UID map to these paths and
  looking up the requested UID. No receipt, output row zipper, or
  incoming cache is involved. `emitted_at` gives the exact per-occurrence
  emission when its UID is unique among reader leaves.
- `selectedRead` indexes the fixed scalar store-payload table by the
  *candidate's guard-read RF selector*. It does not read an assigned
  condition Boolean or treat the fixed payload as a fresh SMT variable.
  `selected_local` and `selected_pinned` prove this value is the expected
  guard read for, respectively, an accepted local witness lifted to the
  same inventory and a candidate with reflected active-read agreement.
  The latter selects the latest prefix store, or the explicit initializer
  store if the prefix is empty, never the unspecified Create.
- `run_local` connects that operand to the checked condition evaluator
  on the accepted spine. Its explicit bounds require the read and
  literal to fit and the range to contain 0 and 1. The guard equals the
  ranked arm decision. `inventory_ids` characterizes the static and
  active ranked reader IDs in order; `inventory_active` identifies their
  flags with the checked generic preexecution's actual valuation.
  `reflected_run` uses the existing arbitrary-assignment reflection to
  show that the decoded model feeds the same read and gives the same
  scoped computation as the lifted local witness. It makes no claim of
  equality on inactive selectors or clocks.

The condition model is source-normalized. No captured queued-condition
match is a premise of `PreexecSmt` reflection. Conversely, the separate
queued guard theorem still needs its structural matches, same-valuation
bindings and target-bound facts; the ranked script does not discharge
those obligations. The local scoped computation still needs UID, fuel,
and inline-expansion supplies; actual allocator, SSA and prepared library
realization remains external.

## Relation boundary and regression

`BmcOperationalComparison` runs the composition with synthetic UID and
binder supplies on the zero-prefix case and on nonempty prefixes with
both equal and unequal reads. The two-store 17→18→17 case also runs from a
decoded satisfying pinned assignment with altered unused selectors and
clocks. It uses existing typed/runtime inputs, not receipt relations.
It exercises the ordered static activity, raw candidate order, and
projected `po` and `ctrl` proofs. The raw order comparison is
against `Generic.source.order`; the projected one is against
`Generic.preexec.po`, not the active ranked structural order or CAT's
`sb`. Unchanged receipt checks remain separate.

`GuardJoin.run_alignment` now proves the full ordered action/guard list
and raw candidate list equalities for arbitrary admitted prefix length,
given a successful run, an injective leaf UID supply, and the local
expanded-reader cut below. `alignedRun` checks those obligations without
comparing the returned whole inventory or whole raw relation. Both
inactive positions and ordered edge-list multiplicity are retained.

The prefix proof inverts successful evaluation and order resolution at
remaining reader fuel and uses the checked left store at each strong
binder. `emitted_at`, the ranked prefix/reader path lemmas, and UID
injectivity establish the per-occurrence leaf lookups. The independent
normalized branch walk has the same prefix fold; the initializer product
and its internal Create-to-Store candidate are prepended on both sides.

The local cut checks six proper subexpressions of the terminal frame:
the bound comparison, pure truth case, two unmasked arms, return left
child, and fallback save. Each check evaluates or resolves its own
actual syntax (including registered virtual children) and verifies a
singleton or empty local inventory, a local drop bit, and no internal
candidate edges. The final Boolean is read at the extracted condition
occurrence. Lean reassembles the frame's branch masks and ordered cross
edges. Discharging these local checks solely from `selectSuffix` and
inline registration, without running the additional subpasses, is not
proved here.

## Post-promotion projection

`Scoped.Origin` retains the actual initialized map and reader replay,
the independent cache derivation, and emission distinctness and
freshness facts. `Origin.finalRoles` uses those equations and the scoped
map-write theorem to recover the roles on the actual final map: Create
has thread `-1`, the explicit initializer Store has thread `0`, and
*every* reader leaf, including the inactive arm, has thread `0`. The
reader tree's candidate endpoints belong to its static ID inventory;
adding the initializer leaves covers the complete raw candidate list.

`ActionMap.project_source_partition_order` compares the ordered initial
and ordinary ID lists and the ordered `po` list. It uses supplied rows
for partition and resolved final roles for the same-thread filter. It
requires agreement of those tests, not numeric equality of the thread
tags. In `GuardJoin.projected_alignment`, the scoped tags `-1`/`0` thus
correspond to the generic `tid+1`/`tid` classes for any `tid`. This
comparison preserves edge direction and duplicates. The result proves
that Create is alone in the initial partition and has no `po` endpoint;
the explicit Store is ordinary and can be a `po` source, not a target.

`projectedRun` checks the same conditions as `alignedRun` and returns
both raw and projected agreements without comparing the outputs. The
zero-, one-, and two-prefix regressions use generic thread `22` and
scoped thread `0`, including the noncanonical decoded assignment.
Neither raw order nor projected `po` is identified with active ranked
order or CAT `sb`.

## Control dependencies

`Origin.taintReplay` records the actual source taint walk with the
pre-order map and the occurrence-specific pure expansion callback.
`taint_fold` inverts each admitted bound literal store and its discarded
unit binder: the left side leaves the environment unchanged and adds
no `ctrl`, so the suffix starts in the original global environment.
The proof does not need to compare address or data candidates.

`checkCtrlCut` checks the local comparison, test, arm, return (including
the expanded run), and fallback save at their actual paths. It uses the
same pure expansions and environment updates as the replay. It checks
that comparison and test carry the ranked guard atom, that the
condition reads the test binder, and that the six local subwalks add no
nested control. These are additional local admissions, not a proof that
all expansion or rename supplies pass. The tests use the existing
pin-tagged typed/runtime inliner and occurrence-local renaming from the
pure taint work. The two arm cache reads are proved from actual visits
and pre-order role bindings; no arm ID list comes from a receipt or
from a final dependency comparison.

`ctrl_alignment` derives the raw ordered product `[(guard,no),(guard,yes)]`
and joins it to `Generic.source.deps.ctrl`. Projection resolves those
endpoints through the *final* map and filters against the agreed ordered
ordinary `po`, exactly as `Generic.preexec` does. The static projected
list retains both arms, independent of activity. The guarded relation
(`Preexec.guardedB`) tests both endpoint activities; the regressions check
that only the selected arm survives, for equal and unequal reads. The
CAT bridge imports static memberships and activity separately, and the
pinned SMT lane encodes guarded checks rather than the raw ordered taint
walk. Neither phase is identified with this list theorem. The
noncanonical decoded choices use the same `controlRun` proof path.

## Address and data dependencies

`taint_fold_deps` also inverts the prefix stores' memory contributions.
The literal RHS preserves the environment and contributes no atoms, so
there is no data edge. The checked store pointer names the selected
global by binder key. Address candidates vanish when that key is bound
to `[]`; this is a real lookup premise and the scoped singleton-global
initialization discharges it. The discarded unit cannot change it.

`checkMemoryCut` uses the six actual reader transitions above. It checks
empty address/data contributions at those cuts, not on the whole walk.
This includes both arm environments and the return's expanded child.
`memory_frame` reassembles the traversal; the branch adds only control
candidates, and the ordered address/data lists are concatenations of
local contributions. `memory_alignment` thus proves ordered equality
with the empty lists in `Generic.source`, then inverts final projection:
resolving and filtering those empty lists gives the same ordered lists
as `Generic.preexec`. These facts are about raw and static projected
lists, before activity tests. The existing zero-, one-, and two-prefix
runs, including equal/unequal reads and noncanonical decoded choices,
pass the local memory checks with the pin-tagged typed/runtime inliner.

### Structural reader cuts

The preferred order path now derives the local results from the effect
scaffold. `Local.checkTruth` recognizes the pure specified alternative
and the two pure nondeterministic alternatives. `Local.checkStoreArm`
uses the six actual sequence child UIDs and the emitted store leaf;
it constructs the order tree rather than comparing a returned order
list. `Local.checkReturn` recognizes the terminal load/result bind and
reads the registered pure expansion at the actual `Erun` path. It derives
one retained load and a dropped continuation. That virtual child is
separate from the registered `Esave` fallback.

`checkTruthTaint` checks the typed truth syntax, the actual singleton
input atom, and the two empty cache lookups. The binder update and
absence of candidates are derived. `checkStoreArmTaint` checks the
literal/signed-int/global-address shape and binder keys and reads the
actual untainted global. It derives the clean tuple binding, then runs
only the two pure conversion payloads with the real occurrence-specific
callback. It uses the actual post-conversion pointer lookup and RHS
atoms for the store, and checks that the second conversion leaves the
global lookup clean. This preserves the full resulting environment for
the next arm, not just a projected subset of bindings. Both structural
paths construct empty dependency lists as a consequence, not a check
on a full reader walk.

`checkReturnTaint` derives the result-load taint from its typed pointer
binder, the clean global lookup and the actual ranked leaf. It binds
that atom to the result symbol and checks the actual substituted pure
call at the virtual `Erun` child against the source converter, argument
binder and signed-int type. It runs the pure callback at the virtual
child’s occurrence path and checks that this invocation carries the
load atom. The pure result and its full environment are retained. The
syntactic unit epilogue, not the invocation, accounts for the empty
atoms at the outer return cut. This is independent of `Esave`.

`Local.checkComparison` derives the single guard-load order tree from
its two literal-pair handoffs and the actual child UIDs and leaf. The
taint recognizer reads the clean global through the typed pointer
binder and checks the ranked guard-load occurrence. For each comparison,
it copies the union of that atom and the clean literal to both tuple
binders, checks the specified-case binder keys, and evaluates only the
two typed converter payloads at their actual pure paths. Their local
singleton results propagate through the equality and literal
alternatives by construction. No whole comparison subwalk is compared.

`structuralRun` uses all six local structural admissions with no replay
fallback in the cut checks. It runs the actual scoped producer as the
reference, then derives ordered raw and static projected addr, data and
ctrl agreement without comparing any final dependency lists. The pure
converter atom/lookup checks, UID and run-depth supplies, child-cache
reads and model choices remain explicit. The narrower structural
recognizers do not claim completeness: the older entry points retain
replay fallback when a shape or lookup does not suffice. The typed
zero-, one-, and two-prefix cases and noncanonical decoded choices
exercise the no-fallback path. Negative tests include low fuel, missing
leaf/global/inline lookup, erased guard atoms and a substituted return
argument naming the wrong binder. Upstream allocation, SSA and solver
realization remain separate; there is no whole-checker parity claim.

### Derived local occurrence registration

[`Occurrence.run`](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Generic/GuardJoin/Occurrence/Defs.lean)
feeds `structuralRun` from the accepted typed file and a runtime Core
document with the matching pin field. It computes the effect UIDs and
pure alpha-names from occurrence paths. It looks up the actual callee body
in the typed/runtime declarations and performs substitution on demand; no
UID, rename, or expansion table is supplied. The scoped producer still
finds and registers the `Erun` and `Esave` children from the reader syntax.
`Occurrence.reader_registered` specializes that registration proof to
these UIDs: at any root, successful frame parsing, the source label-search
miss on the branch, and the label/formal key equalities imply registration
of the two substituted bodies, without a UID lookup or aliasing premise.
`Occurrence.binder_key_eq` says two generated binder keys in the same
namespace coincide exactly when the effect, pure and binder paths coincide.

The existing typed zero-, one- and two-prefix tests and a noncanonical
decoded choice use this entry point. They reject a mismatched pin, denied
run or pure depth, and exhausted pure substitution fuel. The depth
admissions, substitution/walk fuel, model choices, and reserved alpha-name
digest remain explicit. Name freshness relative to original symbols requires
reserving that digest (not inferred from the pin field). The runtime pin
field is not an authenticity proof. Normalized UIDs and binder names are
not the installed checker's numeric names. No proof yet identifies these
registrations with all actual pinned registrations or derives the pinned
action/operand/model correspondence from them. The existing receipt bridge
remains a separate checked observation for its captured invocation.
