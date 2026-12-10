# Production Core and byte decompilation

The [section theorems](../../../Silmaril/Wasm/Wax/Full/Decompile/Sections/Thms.lean)
give two ways to reason about [production conversion](../../../Silmaril/Wasm/Wax/Full/Decompile/Convert/Defs.lean).
Use `Fields m d` to specify the exact Wax AST. Use `Admissible m` when only acceptance matters.
Both directions hold for every module. Neither predicate calls the module decompiler.

| Theorem | Result |
| --- | --- |
| `decompile_iff` | `Convert.decompile m = .ok d ↔ Fields m d` |
| `admissible_iff` | `(∃ d, Convert.decompile m = .ok d) ↔ Admissible m` |
| `decompileBytes_iff` | The exact AST criterion with an existential Core witness satisfying `Encodes` and `WithinLocalsLimit` |
| `bytes_admissible_iff` | The same byte criterion with output erased |
| `decompileBytes_eq` | A decoder error preserves its diagnostic. A decoded module gives exactly the Core result, including failures. |

## Where production can stop

The table follows execution order. It inventories guards in the implementation.
The acceptance theorems characterize success and its complement. They do not prove
that each defensive diagnostic is reachable or uniquely determines the bad input.

| Stage | Check and failure |
| --- | --- |
| Bytes only | The [Core decoder](../../../Silmaril/Wasm/Binary/Core/Readback/Thms.lean) must read a grammar encoding with at most 50,000 locals per function. Failure gives `.input (.undecodable detail)`. This cap is a decoder restriction. Core entry has no such check. |
| Both entries | [Validation](../../../Silmaril/Wasm/Wax/Full/Decompile/Input/Thms.lean) must establish `ModuleValid`. Failure gives `.input .invalid` before any conversion checks. The byte entry validates in `ofBytes` and again in `decompile`. |
| Recovery | The expression recovery failure branch is unreachable after validation. [Stack folding](../../../Silmaril/Wasm/Wax/Full/Decompile/Stack/Thms.lean) returns one forest per function and flattening restores every body. This length equality prevents silent truncation by `zip`. |
| Export order | Regrouping by field target must reproduce the original list of name/index pairs. Targets run through function and global imports in import order, then defined memories, globals and functions. An exported imported memory has no target in the sole-memory layout. |
| Start | A start index below the function import count fails, even for a valid imported start. |
| Types | Each group must be a singleton final function type with no supertypes. Parameters and results must be numeric. Vector and reference values have separate errors wherever `valType` runs. |
| Imports | A function index into the type definitions must select a function type. Global imports need a numeric value type. A memory import must be the only memory and can coexist with function and global imports. Table and tag imports fail. |
| Globals | The value type must be numeric. The entire initializer must be one integer constant, floating constant or global read. Validation checks typing separately. |
| Functions | Each type lookup must find a function signature. Its parameters, results and the locals must be numeric. Each recovered top-level tree must convert at label depth one, as detailed below. |
| Remaining sections | Any defined table, data segment, element segment or defined tag fails. Defined memory conversion is total after these guards. |

All conversion rejections use `.outOfDomain`. The
[contracts](../../../Silmaril/Wasm/Wax/Full/Decompile/Sections/Defs.lean)
retain production's modulo-`2^32` index construction. No count bound follows merely
from validation. For distinct targets or a permutation argument, use the explicit
[export index-space bounds](../../../Silmaril/Wasm/Wax/Full/Decompile/ExportOrder/Thms.lean).
These theorems never sort the input exports.

### Per-tree boundary

`Body` leaves one `Convert.term` equation per top-level tree. Children are converted
before their parent, first arguments at the same depth, then nested forests one level
deeper. Assembly chooses statements and holes before calling `node`. The following
are the remaining failure cases at that boundary.

- Typed select fails separately. The catch-all rejects heads outside numeric scalar
  instructions, local and global access, direct call, nop, unreachable, drop, untyped
  select, the memory operations below, block, loop, if, return, br, br_if and br_table.
- Every branch target, including the br_table default, must be below the current depth.
- Block types accept empty and single numeric values. Indexed types must name a
  function, have no short form (a parameter or at least two results), select the first
  final supertype-free match and have a numeric signature. Parameterized blocks can pass.
- Memory nodes require no nested bodies. Size, grow, fill and copy require respectively
  zero, one, three and three assembled operands. Loads require one and stores two.
  Full-width scalar accesses also check the alignment exponent against log₂ of the byte
  width. Packed accesses distinguish bad shape from a bad argument, requiring strictly
  narrower width and alignment bounded by the packed byte width. Module validation
  handles indices, address typing and offsets.

## Source and recompilation

The [source theorems](../../../Silmaril/Wasm/Wax/Full/Decompile/Sections/Source/Thms.lean)
compose the exact field relation with a [source contract per field](../../../Silmaril/Wasm/Wax/Full/Decompile/Param/FieldRoundTrip/Defs.lean).
Each witness supplies its printed ASCII spelling, lexer segment and parser cursor
within the production token allowance. No caller supplies a fuel bound.
`source` proves production rendering and `parseString` succeed and the parsed AST
equals the decompiled AST after relocating to `Loc.dummy`. The `memories` instance
discharges all these obligations for any ordered list of valid plain memory definitions
alone, including mixed address widths and every grammar encoding.

`pipeline` additionally requires that every such located AST lowers and resolves
to a payload equal to the plain Core embedding. The [bridge inverse](../../../Silmaril/Wasm/Wax/Full/Compile/Bridge/Module/Thms.lean)
then gives **exact Core equality**. This premise remains to be established for general
field combinations, as do the per-tree and source witnesses. The memory-list
instance stops after parsing. No general WAT, execution or observational equivalence
result follows here.

`bytesClosed` transfers the conditional fixed point to every decoder-accepted input.
Re-encoding agrees with the [canonical encoder](../../../Silmaril/Wasm/Binaryen/Exe/Encode.lean)
even when encoding fails. Positive canonical bytes require encoder success
([byte closure theorems](../../../Silmaril/Wasm/Wax/Full/Decompile/PipelineBytes/Thms.lean)).
In particular, vector counts, UTF-8 name lengths, local counts, code entry sizes
and section sizes must fit their unsigned 32-bit fields. The decoder can discard
custom sections and accept padded encodings. Raw byte identity is only justified
for a fixed encoding such as the encoder's own output under the readback hypotheses.

## Scoped build

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Decompile.Sections.Tests
```
