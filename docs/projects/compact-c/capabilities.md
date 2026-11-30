# Capabilities and evidence

| Fragment | What it supports; where it stops | Generic kernel result and its premises | Exact C / Ail / Core evidence |
| --- | --- | --- | --- |
| Signed int | Nonnegative signed-`int` literals, initialized slots, checked addition/comparison, ordered locals and terminal branches. Refuses other widths, loops, calls and memory. | `FunctionProjects.activation`: accepted exact Ail body, matching frame types and initialized in-range parameters, fuel ≥ `body.fuel + 2`; same C0 return/effects or signed-overflow stop after argument setup. `Body.run_toFlow` preserves the original return or stop for every slot array. | Kernel Ail projection and exact elaboration for `add3` and `max2`; concrete forced Core runs at the documented seeds. |
| Scalar | Six LP64 integer types, typed literals/slots and explicit casts. Unsigned narrowing takes a residue; out-of-range signed casts decline. Dynamic definedness is checked separately from type and scope. | `Scalar.eval_toAil`: successful compact evaluation, matching slot-to-symbol reads and depth-bounded fuel give the same value and unchanged environment on the generated canonical Ail. `Scalar.body_run_agrees` composes local same-type cast replacement on matched declarations and statements, with depth room for inserted casts. | Handwritten wire and independently parsed source agree at the listed inputs by returned value. The bounded Core runs use first-choice scheduling, with captured SQLite runtime bindings for the wrapping witness. Separate checks exercise binary64 parameter operations and named `char[]` initialization and decay. The selected Lean port lacks floating literals, explicit floating casts and returns, and anonymous string objects. See the [scalar fixtures](scalars.md#evidence). |
| Layout | Fixed naturally aligned LP64 slabs, direct field reads, complete-type `sizeof`, direct `offsetof` and same-array pointer arithmetic. Refuses packed fields, bit-fields, flexible arrays and cross-object arithmetic. One-past formation is allowed; a load is not. | `Layout.readMember_at`: matching live object, tag, schema and field metadata yield the typed cell read. `Layout.onePast`: admitted aligned, bounded live array and representable scaled offset to its end give formation and load rejection. `Layout.read_continuation` composes a projected read and related continuation on related entries. | Exact member projection (tree and origins) and elaboration are kernel equalities. Structural Ail queries give `sizeof = 12` and `offsetof = 4`. C2 and Core return 37 at the seeded entry. Pointer addition is model-only. |
| [Layout + scalar](layout-scalar.md) | Read an initialized signed-int member of a live, naturally aligned slab, then pass its value to a typed scalar continuation in slot 0. Admission and cast evaluation can stop. | `LayoutScalar.run_agrees` relates the direct and projected Flow runs, including matching stops, under `EntryRel` for object identity, tag, slab, field metadata, alignment and the initialized value. `LayoutScalar.run_readonly` preserves the entire Layout state on success. | Kernel equality checks the quoted typed Ail elaboration. C2 and corrected Core check the actual field load and the cast for seeds 37, -1 and 300, producing 37, 255 and 44. The explorer displays the exact artifacts and bounded results without a verified stage. |
| Template | Expression and statement holes carry distinct kinds and IDs, with checked slot prefixes. `ExprType` contains only `i32`. Statement fills reject declarations and unlisted slots. | `Template.Program.run_agrees`: both fillings instantiate, fixed expressions and fills agree locally, and local pushes preserve the relation. Entry admission is a separate executable check. `Template.doubling_run` requires an admitted entry, successful in-range expression fill and the `continues` premise, which requires fallthrough with the extended store unchanged. | Checked codec and two concrete filling choices. No Ail extraction or Core relation is claimed. |

## Do not conflate these checks

1. **Shape and typing:** a partial projection preserves the specified structure
   on acceptance. Rejection is not necessarily source UB.
2. **Elaboration:** an exact Ail-to-Core equality identifies the elaborator's
   output, not its behavior.
3. **Fragment semantics:** local equality or agreement under the stated slot,
   object, cast and fuel invariants. The shared deterministic Flow shell has no
   implicit block lifetime or cleanup.
4. **Concrete execution** checks the loaded value and returned result for the
   stated entry, fuel and scheduler choice. The joint fixture's `-1` and
   `300` seeds distinguish the returned residue from the original field.

A generic bridge still needs to show argument setup establishes related entries
and to relate those entries to live Core objects, preservation of their state
relation through effects, and safe termination with matching observations in
all admitted Core schedules. The individual theorems do not establish this.

The explorer's verified badge is specific to a declaration and exact artifact
bytes checked by the exporter. The neutral scalar, template and field-cast panes have
checked codecs and model laws but no theorem binding those displayed panes.
Slot stores also differ: signed-int and template use an append-only
`Array Int`, scalars use typed slots with a cap of 256, and layout adds a
read-only object table and rejects initialization of an occupied slot.
