# Checked chain correspondence to an upstream candidate receipt

This is a first C1 bridge for the writable-global lane. It compares the chain adapter's generated inventory to independently captured stages of the pinned Cerberus candidate, not to another view reconstructed from local RF or SMT. There are two checks, neither of which authenticates the input bytes or proves an upstream executable correct.

## What the pin constructs

At Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`:

- `backend/bmc/bmc_incremental.ml:4752–4856`, `intermediate_to_bmc_actions`, turns intermediate scalar `ICreate` into an unspecified initialization write through `do_create`, and `ILoad`/`IStore` into actions carrying the intermediate pointer and value expressions. It inserts leaf emissions in `bmc_action_map` by `aid`. `do_actions_e` (`4882–4918`, `4941–4944`) looks up an `Eaction` by UID, visits both `Eif` arms with guards, and guards the right `Esseq` child with the negated drop-continuation flag. It records enclosing UID-to-aid lists as well as leaf emissions; those lists alone do not identify a rooted leaf. No `aid = rank + constant` premise is used by the bridge.
- `do_po_e` (`4987–5060`) builds sequence cross products from scoped UID action lists. For `Esseq` it also updates left-action polarity in the map. `do_file` (`5502–5535`) combines global/function actions and raw relation candidates before `mk_preexec` (`5418–5455`). `mk_preexec` resolves endpoints through `bmc_action_map`, partitions the **supplied action list** by initial thread, filters `po` by equal thread and `asw` by parent/child thread, and filters dependencies by membership in `po`. The skeleton capture observes that action list and raw/projected edge lists, not every intermediate or overwritten map entry. The separate provenance hook records actual emission UID, ID, owner, rooted effect path, original location and origin at the leaf.
- In `backend/bmc/bmc_conc.ml`, GenericModel builds its own action and Event maps (`1907` and adjacent fields). `extract_execution` (`1948–2017`) joins the maps by `aid`, evaluates the Common guard in its model without completion, and reads active load/store address and `rval`/`wval`. The projected observer additionally retains the primitive value and inclusive base/max fields and checks the AST-and-ID joins at that same extraction call before blocking. It is distinct from generator-stage emission.

## What the checker proves

[`Receipt.checkStatic`](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Generic/Receipt/Defs.lean) consumes the parsed skeleton and provenance for a `Generic.Checked`. It resolves each inventory path in the actual typed initializer/procedure and matches the complete rooted identity, not a positional or same-form match. Success proves a bijection of upstream and local action IDs; roles, polarity and initial partition agree under the binding, including distinct Create and explicit initializer store. It checks the exact raw `po`/`ctrl` lists against the scoped source and the separate projected `po`/`asw`/`ctrl` lists against Preexec. This does not equate numeric thread IDs. Neither arm's static row is dropped.

`Receipt.checkSample` uses the existing `Projected.check` against the skeleton, Common source, dependencies and enumerator iteration. Through the same ID map it compares *observed* guard bits to local activity and checks the typed primitive constructor and integer at each active row against the adapter's fixed read or write slot. It checks active inclusive event base/max against the supplied model-side span. `Sample.agrees` gives the mapped ID and common observation for every local vertex; the span equation is a separate field. Active Create has `unspecified_Int(signed int)`, not a number. An inactive arm has only the false guard in this bridge, not an asserted payload. Base/max equality is not provenance or allocation validity, an exclusive allocation bound, numeric Raw address equality, or a proof of pointer expression semantics.

| Fact | Independent input | Local comparison |
| --- | --- | --- |
| Static inventory and raw/projected order | `skeleton-v1` at `mk_preexec` | `Generic.Checked` inventory, scoped source and Preexec |
| Leaf identity | `provenance-v1` recorded at actual emission | Typed path resolution and stored `Generic` role |
| Guard bits and active scalar operands | `projected-v1` model readouts joined to the Common/Event/iteration receipts | Evaluated local guards, fixed scalar read/write facts |
| Active event endpoints | Same `projected-v1` readouts | The separately supplied model-side span |
| Raw initialized entry and target setup inputs | Not manufactured from this bridge | Existing checked Raw initializer and supplied `LocationInput`; the fixture obtains the inclusive span from the observed initializer endpoints |

The unchanged checked captures represent the **empty extra-store chain**: Create, explicit initializer store, guard read, both arm stores, and result read. The observed sequence by mapped vertex is `unspecified Create; write 17; read 17; write 23; inactive; read 23`. The renumbering, bad ID, and stale `specified_Int` numeral used by `BmcOperationalComparison` are synthetic controls, not extra receipts. The stale operand still passes the structural projection join but fails agreement with the chain. The nonempty store-chain and false-arm runs elsewhere in that test remain synthetic and do not discharge C1 upstream premises.

## Pointwise registration before the graph join

[`Registration.check`](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Generic/Receipt/Registration/Defs.lean)
resolves an individual ranked vertex in the actual typed initializer or
reader. It joins the complete rooted leaf identity (owner key, path,
origin and location) to pinned leaf provenance, then checks the addressed
action row's kind, polarity and initial partition. It rejects conflicting
emissions sharing a rooted path, emission UID or action ID, and requires
exactly one row with the selected action ID. Raw/projected edge lists and
model readouts are not read by this check.

For any two successful leaf registrations in the same observation,
`Leaf.uid_eq_iff` and `Leaf.aid_eq_iff` prove that equality of the respective
pinned keys is equivalent to equality of the normalized `(root, pathCode)`
keys. This relates keys without equating their numeric values and without
assuming that the whole static receipt checker has succeeded. The unchanged
capture exercises all six leaves (including the inactive arm and the two
initializer leaves) with the edge lists removed and the provenance order
reversed. A separate readout at the derived pin action ID sees the captured
guard value; the registration theorem does not claim operand evaluation.

This relation is partial: it needs the actual per-leaf observations and
does not establish that the pin reaches/emits every typed leaf, that the
capture covers other invocations, or that a registered action evaluates to
the local operand or valuation in every model.

`Registration.readerWitness` derives the reader inventory, exact scope UID,
and ranked leaf lookup from a successful normalized scoped run. The proof
uses the successful call's origin and structural reader cut, not a replay or
comparison against its final output. At a ranked reader path,
`Registration.generatedReader` takes the local typed site resolution and
just the per-leaf `PinLeaf` premises above. It constructs a registration
whose normalized key is `(.reader, pathCode path)` and whose local action
is `rankId r`, linking those same values to the producer's scope. The
existing capture supplies premises for the guard leaf only; synthetic
nonempty prefixes exercise the local witness without claiming pin coverage
of those prefixes. Create and explicit initializer Store remain separate
and do not enter this reader theorem. Pin emission, action-row generation,
and operand/solver realization are still external.

## One captured RF selector

`Receipt.Sample.readFromSelector` takes a supplied local witness and one read
vertex. It maps both that vertex and the selected source through the checked
occurrence map. For an active captured read and active non-read source, it
checks the `rf_inv` application against the read's Event and compares the
retained value with the selected source's Event term in the same pre-block
term table. This compares one witness field, not witness validity or general
RF agreement. `Sample.readFromSelector_sound` exposes that same join as a
proposition, and `readFromSelector_decode_encode` identifies the mapped
source after round-tripping the supplied choices through the local
`WitnessSmt` codec. That codec fact establishes only preservation of the
selector. The separate `Sample.readFromSelector_of_holds` uses the existing
ordered-slot reflection: pinned coherence forces the latest guard writer in
any satisfying model of the specialized local script. The canonical lift's
successful receipt comparison then transfers to the decoded selector in that
model. The pinned receipt regression supplies the independent comparison
premise for installed source `1` and checks the signed read bounds needed to
construct a satisfying local model, so the implication is not vacuous. That
constructed model is only an existence witness: the theorem constrains any
model satisfying the same local script. No solver invocation or model identity
is needed, and neither clocks nor inactive selectors are identified with the
installed model.

On the unchanged pinned sample, the lifted local witness selects the explicit
initializer store (`1`) for the guard load (`2`). Changing only that selector
to the synthesized Create (`0`) is rejected. The control checks that Create
still resolves to a distinct active non-read Event, so rejection is not caused
by a missing endpoint or false guard.

## One ordered installed location equation

`Receipt.Sample.readWriteCell` starts with the checked occurrence-to-action ID
map and the checked pre-block sample. It compares the two projected Event
constructor terms structurally with those of the linked memory capture (local
term indices are not shared). The checked `SameLocation` sidecar supplies the
exact queued equation for that ordered pair. The checker interprets its RHS
using the base indices and the write's inclusive maximum from the very same
sample. It also matches the queued equation's left-hand term structurally with
the `extra/same_loc` application retained by the projected model observer (the
wire encodes relation names in hex). Both the RHS result and captured model bit
must equal the local matrix cell. It neither evaluates a Core pointer binder
nor assumes that local and installed action IDs coincide.

`BmcOperationalComparison` checks the guard load to the explicit initializer
store, in installed order `(2,1)`, and rejects the reversed input to this
read-to-write checker. It uses unchanged pinned receipts; a separate synthetic
negative control flips only the captured application bit and is rejected by
the existing sample checker. A second control substitutes the reverse
application while preserving the RHS, pair metadata and queue slot: it passes
the inventory join but fails exact equation linking. The check concerns one
active pair in one model;
it does not authenticate the receipts, cover other calls, or establish payload,
complete checker or enumeration parity.

`Sample.readWriteCell_sound` turns a successful result into a proposition:
there exist provenance-derived endpoint IDs and evidence tying the exact
read/write Event constructors, read and write spans, ordered equation, and
captured application bit to that local cell. The span test in the conclusion
is the inclusive test `write.base ≤ read.base ≤ write.max`.

The next witness-dependent check is the **active guard read's RF selector**.
The projected receipt already retains its `rf-inv` application and Event
value, as well as the checked builtin `rf` cells. Given one explicit local
witness, map the selector's local source vertex through the same provenance
map and compare its Event constructor with that readout for the guard load.
On the pinned sample the expected source is the explicit initializer store
(installed `1`), not the synthesized Create (`0`); the just-checked location
cell is `(2,1)`, whereas the `rf` edge is oriented `(1,2)`. A changed-selector
control can hold the receipt fixed. This needs neither blocker replay, new
`rval` production, nor pointer-lifetime lowering. It would check one supplied
local witness field against one captured model, not identify the entire local
SMT model with the upstream model.

## Active RF and coherence primitive agreement

`Admission.PrimitiveAgreement.agreement_of_check` checks all six activity bits
and both oriented primitive matrices on every ordered active pair. One strict
admission table from the expanded ECO receipt supplies the installed builtin
`rf`/`co` operands. The other matrices are from the reconstructed local
pre-execution candidate: the selectors pick the last active source write in
local order, the clocks are local ranks, and `sameLoc` is built from the
local typed event kinds and supplied scalar span. The scalar setup is shared;
no installed relation cells, selectors, or clocks are copied into the local
candidate. In particular its result-read clock differs from the installed one.

The checked Event equivalence comes from the rooted occurrence inventory, not
an assumption that local vertex numbers equal Cerberus Event IDs. The regression
includes initial Event `0` before output filtering. Active RF is
`[(1,2),(3,5)]`, and active `co` is `[(0,1),(0,3),(1,3)]` (earlier to later).
Reversing RF or adding the foreign `co` cell `(3,0)` fails. A nontrivial
local renumbering succeeds only with the corresponding change of equivalence.
This does not transport `po`, `asw`, or `loc` as independent primitive matrices,
and it does not identify the two full CAT environments or prove a reverse result.

## Generation soundness and completeness boundary

The checker gives a **two-sided finite inventory correspondence for the captured invocation** and a **pointwise observation correspondence for the sampled model**. Neither implies that every bounded upstream candidate is covered or that every accepted local candidate is produced upstream. For additional chain inputs the producer must supply emission inventory/provenance at the same scoped leaf calls, raw relation candidates and the `mk_preexec` projection, and the actual action/Event joins and evaluated guard, pointer/span and primitive operands from one pre-block model. A general producer proof must cover UID lookup and continuation/branch guard construction, sequencing and projection for all accepted source spines, and relate evaluated operations and admitted models rather than replaying these six observations. The active RF/CO comparison above is limited to this admitted cut; it does not cover other candidates or inactive pairs. This bridge does not interpret every guard term from emission to extraction, stage all `BindLet`/`mem_bindings` and later VC terms, or prove enumeration/blocker coverage. Those are separate from both this receipt and fixed-input SMT reflection. No upstream execution parity is claimed.
