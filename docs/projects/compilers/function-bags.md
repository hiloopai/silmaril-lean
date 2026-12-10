# Function bags for translation validation

A bag selects one body per scoped function identity and carries its cut and
unassigned material with its owner. The same interface can index byte extents, locally
checked CFGs, and IR. The proof slice covers finite execution to a return or
to the first remaining open port. A two-sibling fixture checks a witnessed
link, flattens it, and lifts two local simulations to an observed bag run.
[Definitions](../../../Silmaril/Semantics/FunctionBag/Defs.lean) ·
[Theorems](../../../Silmaril/Semantics/FunctionBag/Thms.lean) ·
[Fixture](../../../Silmaril/Proofs/Semantics/FunctionBag/Example.lean) ·
[Typed SQLite export bag](../databases/sqlite-named-bag.md)

## Representations and evidence

| Bag | Body and meaning | Evidence needed for the next boundary |
| --- | --- | --- |
| Raw assembly extents | `ExtentBag` uses `Machine.Region.Segment`. `Elf.Staged.Decomp.Decomposes` tiles the section with selected function extents and gaps. The small x86-64 SQLite 3.54.1 fixture's `decomp_12` is such a witness. Its selected symbol represents an extent even when another symbol aliases it. Keep gaps, unsupported entries and disputed overlaps in the residual inventory. | Record the file and table provenance, prove the slice and coordinate mapping, and supply the entry and decode/placement evidence separately. [Decomposition API](../../../Silmaril/Elf/Staged/Decomp/Thms.lean) · [SQLite section witness](../../../Silmaril/Elf/Staged/CorpusVariants/Sqlite/N3541/Small/X8664/O2/Unstripped/Libsqlite3So/Decomp.lean) |
| Locally checked assembly CFG | `CheckedX86Bag` uses the existing `CFG.Certified` with exact decoder edges among instruction starts and recomputed outward labels. This particular checker rejects calls and returns. Coverage of retiring steps also needs the loaded-byte premise. | Match CFG rows to exact extents or subregions. Use the existing region support, first-exit and call-event contracts to justify complete classification on the admitted path, including ownership, traps and outward transfers. A function can need multiple such regions. [CFG contract](../systems/elf-region-cfg.md) · [First-return adapter](../../../Silmaril/Machine/Region/Calls/Thms.lean) |
| IR | `IRBag` supplies a body type. Its interface distinguishes direct internal handoffs from named open imports. For register-only leaves, `X86.PureLeaf.Program` and the [#5522](https://github.com/hiloopai/silmaril-lean/pull/5522) register extension already give concrete independent checks and simulated executions. | For every reached entry, provide the body checker proof, state relation, effects and ABI-side premises. [#5512](https://github.com/hiloopai/silmaril-lean/pull/5512) supplies exact mapped bytes, SysV return-slot premises and a finite first-return trace with an eight-byte read. These leaf results can supply local return clauses on their respective domains. [Machine headers](../../../Silmaril/Machine/FunctionBag/Defs.lean) · [Leaf replay guide](../databases/sqlite-pure-translation.md) |

Use a manifest-scoped owner and local slot for identity. Preserve symbol
aliases as named entries for the same ID, and keep artifact digest, symbol
table/index, file slice, section offset, and placed address as evidence in
their own coordinates. A change of placement does not rename a function.
ET_REL uses `Elf.Region.sectionMapping` for file-backed executable section
offsets. Carry the supplied static layout, symbol resolution, applicable
relocation and section-patch facts from the existing linker into
`LinkPolicy.placed`, then prove fetch and memory assumptions for the chosen
execution model. The layout witness can relate all sites jointly. Loader and
load-bias behavior require their own proof. Neither a symbol spelling nor a
resolved addend supplies that proof.
[ELF region definitions](../../../Silmaril/Elf/Region/Defs.lean) ·
[Static link facts](../../../Silmaril/Formats/ELF/Link/Thms.lean) ·
[x86 relocation facts](../../../Silmaril/X86/Linking/Thms.lean)

`Bag.decomposition` projects a selected inventory into the existing
`Function.Decomposition` at a client-chosen identity map. Its broader
relation still admits multiple body proposals and has independent coverage
and ownership predicates. Reuse `Function.Machine.callStep` and
`Function.Correspondence` to justify which machine transfers actually occur.
Reuse `CallComponent.Graph` and its cut theorem to distinguish exact cut
edges from open sites, retaining call kind in that evidence. The bag adds
ABI and effect summaries to the existing named `CallComponent.Import` and
`Entry` records. Its closed wires project a caller, site and target. A
client needing normal versus tail calls, direct versus indirect dispatch, or
callbacks supplies that semantics at the body boundary.
[Function relations](function-relations.md) · [Call component views](call-component-views.md)

The call component checker and DASL format supply finite cut proposals and
topology evidence. Check one owner per function, every covered ingress
and egress, and open-site coverage independently of which calls appeared in
a trace. An exact SCC needs mutual reachability as well as an acyclic
condensation. Open sites remain open until an operational coverage theorem
justifies a finite replacement. An open edge can reach an in-inventory
function or leave and re-enter. A DAG or parent tree for an enumerated
projection gives no bound on those additional paths. The bag kernel uses
finite execution induction, so that theorem also applies inside an SCC.
[DASL cut checker](../../../Silmaril/Formats/Dasl/CallComponent/Thms.lean) ·
[SCC and event lifting](../../../Silmaril/Semantics/CallComponent/Thms.lean)

## Projecting the declared graph

`Shape.callGraph kind` groups wires and typed imports by `(FunctionId, site)`.
The inventory includes isolated functions. Listed targets come from wires and
exact imports, and an import with `target = none` opens its own site. The caller
supplies `kind` for each key. `callGraph_valid` certifies the projected inventory
given a valid shape, and `callGraph_admits_iff` characterizes its target policies
exactly. Function IDs determine the owner partition. A complete owner cut requires
`CallComponent.Component.Valid` for each proposed `ownerComponent`, including
its obligations for incoming open calls. `owner_hasImport_iff` and
`owner_hasEntry_iff` recover the typed FunctionBag ports behind that view.
`CallEntrance` and `CallImport` expose the full named cut records with typed
witnesses. Entrances preserve the optional caller site, and imports preserve
the caller site and either an exact target or an unresolved target policy.
`callImport_site` connects each such import to its row in `callGraph`.
[Graph API](../../../Silmaril/Semantics/FunctionBag/Graph/Thms.lean)

`Shape.dispatchCFG` starts at an inventoried function, projects installed wires
to internal successors and uses the full typed import records as exit labels.
`NamedCFGEntry` names internal roots through the declared exports, including
aliases for the same target. `NamedCFGExit` names the typed import label and
identifies an outgoing edge at its caller. These relations describe the raw
dispatch topology. Region-tree facts require an independent certificate.
`dispatchCFG_tree` reuses `LabelCover` for an independently supplied region tree.
`LocalSiteCover` relates the bag's site keys to internal or exit labels of
each caller's local CFG using a supplied coordinate map. A checked x86 body
can supply `CFG.Row.flat`, and `localSiteCover_tree_iff` transports the same
obligation through a covered tree lift. Executable coverage still requires a
body model that classifies its admitted steps, and extraction coverage requires
evidence tying that model to the selected object bytes and scope.
[Checked byte CFG view](../../../Silmaril/Machine/Region/X86/CFG/View/Thms.lean) ·
[Region CFG bridge](../../../Silmaril/Semantics/Region/Tree/CFG/Thms.lean)

Exact link flattening preserves site-level call admission while changing
the installed dispatch. `binding_boundary` gives the named input ports and
the installed wire, and `flatten_callImport_iff` identifies the unresolved
names that remain imports. Any dominance claim for the linked graph requires
its own certificate. Restriction keeps existing typed ports on the retained
side, keeps wires with both endpoints retained, and requires supplied typed
ports in both directions for wires crossing the selection. The new ports
must account for exactly those wires, and the resulting shape must be valid.
Call admission at retained callers is preserved, including open target bounds.
The SQLite example connects the selected `computeYMD` relocation to its
projected call to `validJulianDay` and keeps the declared `datetimeError`
port visible after linking.
[SQLite graph example](../../../Silmaril/Elf/Corpus/SqliteJulianDay/Bag/Graph/Examples.lean)

## Linking and flattening

- `Shape.append` collects siblings. `Shape.Valid` checks duplicate IDs and
  names, closed-wire endpoints, cut ownership and inclusion of each port's
  effect bound in the bag's bound. `planValid` checks a proposed binding list.
  A binding selects a declared import and export at different owners, matches
  exact target, symbol, ABI and ingress site, and checks that the export's
  possible effects fit the import's allowance. The caller supplies a
  visibility/ownership policy and one collective placement witness. Binding
  an unresolved `none` target is outside this exact-target policy.
- `LinkWitness` records the chosen bindings and placement while keeping the
  original boundary. `flatten` keeps the same member IDs, installs the
  witnessed wires and removes exactly the resolved imports.
  It hides a connected site-scoped export when that site has no remaining
  import. Ambient entries survive, including aliases. `flattenBag` keeps
  bodies and residual data. The bag-wide effect upper bound stays unchanged
  even when the ports that accounted for effects are now internal.
- `flatten_valid` preserves inventory well-formedness, and `dispatch_allowed`
  sends each allowed source move to an allowed flat move. It uses
  source import-name uniqueness to identify the selected binding. The
  theorem `wired_allowed` applies this law to an actual local transition in
  the chosen step relation, preserving its trace and state. A concrete
  adapter must show that its outgoing state is the callee's ABI entry
  state before using that handoff. Given an actual trace bound for a
  provider, `provider_effects` transfers it to the import allowance and flat
  bag bound.
- Reuse IR-specific plugging or linking at the IR layer where its model
  applies. The named cyclic CFG already has packet plugging, and recursive
  RVSDG has typed capture/import tuples, a store and initialization outcomes.
  Connecting either to native code requires a separate state and boundary
  interpretation. This kernel supplies neither an initializer order nor a
  platform-specific symbol resolution algorithm.
  [Packet CFG linking](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Thms.lean) ·
  [RVSDG partial linking](../../../Silmaril/SSA/RVSDG/Interprocedural/Runtime/Recursive/PartialLink/Thms.lean)

## Relations, refinement and composition

`Bag.Rel s t …` is a `SetRel` on bags at two fixed shapes and body types.
`LinkRel s policy` is a powerset of admissible resolutions and placements at
a fixed visible interface. `FlattenRel s t policy` fixes the output
interface as well and keeps the witness and its output equality. All three
inherit `CompleteLattice`: joins are unions, meets intersections, bottom
empty, and top the entire corresponding carrier, including for empty
families. These are lattices of proposals with an inclusion order. Smaller
relations are finer with respect to the same admissible pairs. We place no
lattice operations on finite exact shapes. Union of rows from shapes with
different ownership tables can violate uniqueness, and intersection can drop
a required entry. For positive closure use a shared typed judgment carrier
with independently fixed positive rules and the existing closure lattice.
For arbitrary shape alternatives a powerset completion keeps each shape as
an alternative. It adds aggregate elements beyond the original finite exact
shapes. [Region lattice API](region-lattices.md)

`SetRel.comp` uses one common intermediate bag. When the intermediate
representations or interfaces differ, supply a relation grounded in a
matching or a witnessed boundary change. Composition is monotone in each
operand and preserves arbitrary unions by fixing the other operand.
`SetRel.id` is neutral and `SetRel.comp_assoc` reassociates when the middle
types agree. Reassociating actual sibling link/flatten operations would
further require common bindings, consistent placement, distinct ownership
and agreement on which ports remain visible across the intermediate cuts.
An empty plan leaves dispatch unchanged, and adding an empty sibling is
neutral for linking when the policy and placement are compatible with that
extension. Order-sensitive resolution, ambiguity, and early hiding can
otherwise change the witnesses or usable cuts.

A join preserves soundness if every member is below the same semantic
ceiling, with semantics, observations, assumptions and witness
interpretation fixed. `Bag.Rel.sSup_sound` states this for arbitrary joins.
For a closure-based join the ceiling must additionally be closed under the
selected rules. A union can retain two incompatible placements as separate
alternatives. It gives neither a common layout nor universal validation of
a resolver that can freely select other outcomes. For determinism or
soundness of every permitted resolution, prove uniqueness or quantify over
each admissible witness. Projecting out a witness yields an existential
claim.

## Validation and the datetime handoff

`Validation.lift` starts from a reachable source entry, a related target
state and a finite source run. `Validation.covered` classifies every
admitted local source step and bounds each emitted effect.
`Validation.handoff` re-establishes entry reachability after each internal
transfer. The pointwise clause supplies a target step and related next
state for every such source step and related target entry.
`Matching` preserves member and wire references and maps imports and exports
with their typed contracts. The conclusion supplies a target run with the
same ordered effect trace, a related final state and the matching named
boundary. Every paired target step is allowed at its interface.
The source quantifier is universal over admitted runs. The target run is
existential per source run. Reverse inclusion, determinism, nonvacuity,
and totality require separate evidence.

Strengthening the entry assumption reduces the set of source states that
need simulation. Weakening it requires additional coverage and local proofs.
A caller must establish a callee's precondition on handoff. When matching
interfaces with different contracts, the new provider must accept every call
admitted by the old import and guarantee effects within its bound. Enlarging
a may-effect bound weakens the observation guarantee, and narrowing the bound
requires evidence. This slice compares port ABIs and port summaries exactly
under renaming. It checks provider-bound inclusion when resolving a wire.

For SQLite datetime, consume the independently audited ET_REL → IR → spec
proof and its port manifest. Establish that the pinned bytes, chosen layout
and relocation policy realize the entry and that every admitted execution
is represented by the local step relation. Start at a bounded entry with a
reusable result contract, then add siblings as call and frame proofs become
available. `decide` can already reflect finite manifest well-formedness,
plan compatibility and named dispatch. Small tactics can assemble the
proofs from those decisions and report uncovered rows. Keep semantic side
conditions as goals for the corresponding adapter.
[SQLite datetime public seam](../databases/sqlite-datetime-seam.md) ·
[Fixed-input evaluator](../databases/sqlite-datetime-core.md) ·
[ET_REL coordinates](../compiler-explorer.md#blocks-on-one-side-fragments-on-the-other)

The native adapter must account for registers, flags, stack/return slots,
memory representation and ownership, data relocations or globals, code
stability, and memory observations including reads and writes. The
temporal adapter must fix the clock and local-time request/reply contracts,
statement cache, timezone inputs and errors before discharging those ports.
The fixed datetime spec also has precise calendar and floating-point
domains. Open ports preserve a first request and its state; replies,
resumption, callbacks, faults, stuckness, divergence and infinite traces
need additional semantics. A returning native call can be represented only
with a justified continuation or a sound first-return summary. Coverage
must rule out unintended transfers into residual material or model them
explicitly. This kernel yields no operational coverage for a whole ELF.

```sh
lake build --wfail +Silmaril.Proofs.Semantics.FunctionBag.Example +Silmaril.Machine.FunctionBag.Defs
make check CHECK_TARGETS='+Silmaril.Proofs.Semantics.FunctionBag.Example +Silmaril.Machine.FunctionBag.Defs'
```
