# Function bags for translation validation

A bag selects one body per scoped function identity and carries its cut and
unassigned material with its owner. The same interface can index byte extents, locally
checked CFGs, and IR. The proof slice covers finite execution to a return or
to the first remaining open port. A two-sibling fixture checks a witnessed
link, flattens it, and lifts two local simulations to an observed bag run.
[Definitions](../../Silmaril/Semantics/FunctionBag/Defs.lean) ·
[Theorems](../../Silmaril/Semantics/FunctionBag/Thms.lean) ·
[Fixture](../../Silmaril/Proofs/Semantics/FunctionBag/Example.lean)

## Representations and evidence

| Bag | Body and meaning | Evidence needed for the next boundary |
| --- | --- | --- |
| Raw assembly extents | `ExtentBag` uses `Machine.Region.Segment`. `Elf.Staged.Decomp.Decomposes` tiles the section with selected function extents and gaps. The small x86-64 SQLite 3.54.1 fixture's `decomp_12` is such a witness. Its selected symbol represents an extent even when another symbol aliases it. Keep gaps, unsupported entries and disputed overlaps in the residual inventory. | Record the file and table provenance, prove the slice and coordinate mapping, and supply the entry and decode/placement evidence separately. [Decomposition API](../../Silmaril/Elf/Staged/Decomp/Thms.lean) · [SQLite section witness](../../Silmaril/Elf/Staged/CorpusVariants/Sqlite/N3541/Small/X8664/O2/Unstripped/Libsqlite3So/Decomp.lean) |
| Locally checked assembly CFG | `CheckedX86Bag` uses the existing `CFG.Certified` with exact decoder edges among instruction starts and recomputed outward labels. This particular checker rejects calls and returns. Coverage of retiring steps also needs the loaded-byte premise. | Match CFG rows to exact extents or subregions. Use the existing region support, first-exit and call-event contracts to justify complete classification on the admitted path, including ownership, traps and outward transfers. A function can need multiple such regions. [CFG contract](elf-region-cfg.md) · [First-return adapter](../../Silmaril/Machine/Region/Calls/Thms.lean) |
| IR | `IRBag` supplies a body type. Its interface distinguishes direct internal handoffs from named open imports. For register-only leaves, `X86.PureLeaf.Program` and the [#5522](https://github.com/hiloopai/silmaril-lean/pull/5522) register extension already give concrete independent checks and simulated executions. | For every reached entry, provide the body checker proof, state relation, effects and ABI-side premises. [#5512](https://github.com/hiloopai/silmaril-lean/pull/5512) supplies exact mapped bytes, SysV return-slot premises and a finite first-return trace with an eight-byte read. These leaf results can supply local return clauses on their respective domains. [Machine headers](../../Silmaril/Machine/FunctionBag/Defs.lean) · [Leaf replay guide](sqlite-pure-translation.md) |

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
[ELF region definitions](../../Silmaril/Elf/Region/Defs.lean) ·
[Static link facts](../../Silmaril/Formats/ELF/Link/Thms.lean) ·
[x86 relocation facts](../../Silmaril/X86/Linking/Thms.lean)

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
[DASL cut checker](../../Silmaril/Formats/Dasl/CallComponent/Thms.lean) ·
[SCC and event lifting](../../Silmaril/Semantics/CallComponent/Thms.lean)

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
  [Packet CFG linking](../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Thms.lean) ·
  [RVSDG partial linking](../../Silmaril/SSA/RVSDG/Interprocedural/Runtime/Recursive/PartialLink/Thms.lean)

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
[SQLite datetime public seam](sqlite-datetime-seam.md) ·
[Fixed-input evaluator](sqlite-datetime-core.md) ·
[ET_REL coordinates](compiler-explorer.md#blocks-on-one-side-fragments-on-the-other)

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
