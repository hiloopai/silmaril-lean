# Capabilities and evidence

| Fragment | What it supports; where it stops | Generic kernel result and its premises | Exact C / Ail / Core evidence |
| --- | --- | --- | --- |
| Signed int | Nonnegative signed-`int` literals, initialized slots, checked addition/comparison, ordered locals and terminal branches. Refuses other widths, loops, calls and memory. | `FunctionProjects.activation`: accepted exact Ail body, matching frame types and initialized in-range parameters, fuel ≥ `body.fuel + 2`; same C0 return/effects or signed-overflow stop after argument setup. `Body.run_toFlow` preserves the original return or stop for every slot array. | Kernel Ail projection and exact elaboration for `add3` and `max2`; concrete forced Core runs at the documented seeds. |
| Scalar | Six LP64 integer types, typed literals/slots and explicit casts. Unsigned narrowing takes a residue; out-of-range signed casts decline. Static type and scope admission does not imply dynamic definedness. | `Scalar.eval_toAil`: successful compact evaluation, matching slot-to-symbol reads and depth-bounded fuel give the same value and unchanged environment on the generated canonical Ail. `Scalar.body_run_agrees` composes local same-type cast replacement on matched declarations and statements, with depth room for inserted casts. | Separate concrete Ail/Core casts, binary64 parameter operations and named `char[]` initialization/decay. No generic float/string result; pinned Core uses binary64 for every real type and the selected elaborator rejects floating literals, explicit floating casts/returns and anonymous strings. |
| Layout | Fixed naturally aligned LP64 slabs, direct field reads, complete-type `sizeof`, direct `offsetof` and same-array pointer arithmetic. Refuses packed fields, bit-fields, flexible arrays and cross-object arithmetic. One-past formation is allowed; a load is not. | `Layout.readMember_at`: matching live object, tag, schema and field metadata yield the typed cell read. `Layout.onePast`: admitted aligned, bounded live array and representable scaled offset to its end give formation and load rejection. `Layout.read_continuation` composes a projected read and related continuation on related entries. | Exact member projection (tree and origins) and elaboration are kernel equalities. C2 and Core return 37 with explicitly seeded object identities and field values, not all entries. Pointer addition is model-only: there is no C2/Core pointer-add fixture. |
| Template | Signed-int expression and statement holes with distinct kind/ID, result and slot context. Disallows capturing unlisted slots or adding locals from a statement fill. Not C++ templates or a preprocessor. | `Template.Program.run_agrees`: both fillings instantiate, fixed expressions and fills agree locally, relation preserved by local pushes. `Template.doubling_run`: any admitted entry/checked filling, hole 0 returns a value in doubling range, hole 1 falls through without changing the extended store. | Checked codec and two concrete filling choices. No Ail extraction or Core relation is claimed. |

## Do not conflate these checks

1. **Shape and typing:** a partial projection preserves the specified structure
   on acceptance. Rejection is not necessarily source UB.
2. **Elaboration:** an exact Ail-to-Core equality identifies the elaborator's
   output, not its behavior.
3. **Fragment semantics:** local equality or agreement under the stated slot,
   object, cast and fuel invariants. The shared deterministic Flow shell has no
   implicit block lifetime or cleanup.
4. **Concrete execution:** a seeded return is evidence for that run only.
   A joint field-read/cast runtime example must check the actual cast and
   intermediate value; returning the unconverted field does not establish it.

A generic bridge still needs to show argument setup establishes related entries
and to relate those entries to live Core objects, preservation of their state
relation through effects, and safe termination with matching observations in
all admitted Core schedules. The individual theorems do not establish this.

The explorer's verified badge is specific to a declaration and exact artifact
bytes checked by the exporter. The neutral scalar and template panes have
checked codecs and model laws but no theorem binding those displayed panes.
Slot stores also differ: signed-int and template use an append-only
`Array Int`, scalars use typed slots with a cap of 256, and layout adds a
read-only object table and rejects initialization of an occupied slot.
