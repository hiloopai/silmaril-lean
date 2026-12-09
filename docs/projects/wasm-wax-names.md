# Wax decompiler: names

This part of the [Wax decompiler](https://github.com/hiloopai/silmaril-lean/pull/7689)
reads the names a Wasm binary carries and turns them into Wax identifiers. It has two stages:

| Stage | Module | State |
| --- | --- | --- |
| `name` custom section reader | `Silmaril.Wasm.Binary.Names` (`Defs`, `Thms`, `Tests`) | landed |
| Identifier selection and freshening | `Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc` (`Defs`, `Thms`, `Tests`) | this change |

The reader is Wasm-generic, so it lives with the binary format. Names are optional metadata next to the decoded module: the
verified Core decoder (`Binary.Core.decode?`), validation and `Decompile.Input` are not
changed, a broken `name` section never makes a module fail, and module equality never
depends on names. Exact source-name preservation is not claimed: a name that is not a
usable Wax identifier, or that clashes, is replaced or suffixed (see the allocation stage).

References: the WebAssembly Core 3.0
[name section](https://webassembly.github.io/spec/core/appendix/custom.html#name-section),
and ocsigen/wax `v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):
`src/lib-wasm/wasm_parser.ml` (`parse_name_subsections`, `name_map`),
`src/lib-conversion/namespace.ml` and `src/lib-conversion/from_wasm.ml` (`Sequence`,
`LabelStack`, `sanitize_identifier`).

## Reader

```lean
namespace Silmaril.Wasm.Binary.Names
def readNameData : ByteArray → Except String Report        -- one name-section payload
def readModuleNames : ByteArray → Except String ModuleNames -- a whole module's bytes
def Report.names : Report → NameSection
def ModuleNames.names : ModuleNames → NameSection             -- `{}` when there are none
def NameMap.get? : NameMap → Nat → Option String
def IndirectNameMap.get : IndirectNameMap → Nat → NameMap
```

`NameSection` has one field per index space: `module`, `funcs`, `locals` (indirect, by
function), `labels` (indirect), `types`, `tables`, `memories`, `globals`, `elems`, `datas`,
`fields` (indirect, by type) and `tags`.

### Acceptance

The subsection ids read are Core 3.0's 0, 1, 2, 4, 10 and 11, and the extended convention's
3 (labels) and 5–9 (tables, memories, globals, element and data segments), with upstream's
shapes. `readNameData` fails only when the subsection framing is broken: a truncated id or
size, a size past the end of the payload, or a size LEB128 longer than five bytes. Otherwise
each framed subsection is kept or skipped with an `Issue`:

| Subsection | Outcome | Upstream Wax 0.3.0 |
| --- | --- | --- |
| id above 11 | skipped, `unknownId` | skipped |
| id not above an id already seen (repeat or out of order) | skipped, `outOfOrder`; the first wins | accepted; the last wins |
| contents not exactly of the id's shape: bad LEB128, a count past the end, invalid UTF-8, indices not strictly increasing, bytes left over | skipped, `malformed`; the id still counts as seen | the whole module is rejected (bytes left over are ignored) |
| empty name | kept | dropped |

A malformed subsection's id still counts as seen, so one subsection's bytes decide each index
space. Indices are not checked against the module, because the spec does not require them
to be in range. `Report.conformance` is `standard` (only Core 3.0 ids, no issues),
`extended` (no issues) or `partial_`.

`readModuleNames` checks the header and the section framing (it fails exactly where that
framing is broken, which `decode?` also rejects) and reads the first custom section named
`name`. A later `name` section is ignored (`extraNameSection`). A `name` section followed by
a non-custom section is still read (`notLast`), since the spec only says it *should* come
last. If its subsection framing is broken, there are no names (`malformedNameSection`).

### Guarantees (`Silmaril/Wasm/Binary/Names/Thms.lean`)

- `readNameData_good`: every kept subsection is a well-formed `Subsection` of its id's
  shape, and the kept ids strictly increase. So each name map has distinct, increasing
  indices, and each index space comes from at most one subsection.
- `readNameData_clean`: with no issues, the payload is exactly `NameData` of the kept
  subsections. That is the spec grammar, transcribed in `Defs.lean` on top of the
  repository's `U32`, `Vec` and `Name` productions.
- `readNameData_standard`: a `standard` report is a `StandardNameData`.

These are soundness results, reusing the Core decoder's `readU`, `readName` and `readVec`
together with their soundness lemmas. Completeness and the section walk of
`readModuleNames` are covered by fixtures (`Tests.lean`: 48 checks, positive and negative,
including ones confirming that `decode?` still accepts modules with broken `name`
sections).

## Allocation

```lean
structure Policy where
  valid : String → Bool
  valid_suffix : ∀ s n, valid s = true → valid (s ++ "_" ++ toString n) = true
inductive Kind | regular | type | label          -- reserved: keywords / + type names / none
structure Request where source : Option String; exports : List String
def assign (P : Policy) (k : Kind) (avoid : List String) (default : String)
    (reqs : List Request) : List String           -- entry i names index i
def indexOf? : List String → String → Option Nat
def LabelStack.push (P : Policy) : LabelStack → Option String → String × LabelStack
def LabelStack.depth? : LabelStack → String → Option Nat
```

- **Candidate**, as in upstream's `Sequence.register'`: a valid source name, even a
  reserved one, which then gets a suffix; else the first export if it is valid and not
  reserved; else the default (`f`, `g`, `t`, `x`, …).
- **Labels** go through `sanitize`, upstream's `sanitize_identifier` (`label$1` becomes
  `label_1`, `0_bytes` becomes `_0_bytes`, and `a--b` or any non-ASCII name falls back to
  `l`). Each label is freshened against the enclosing labels.
- **Freshening** keeps a free candidate. A taken one becomes the least free `c_n` with
  `n ≥ 2`; upstream's counter gives `x`, `x_2`, `x_3`, … in the same way. The taken set is
  the kind's reserved words (`waxKeywords`, plus `waxTypeNames` for types), then `avoid`,
  then earlier names.
- **Namespaces** follow upstream's `convert`. Functions, globals, memories, tables and data
  and element segments share one `assign` call (the caller concatenates the requests).
  Types are `.type`. Tags, each function's locals and each struct's fields have their
  own. A function's locals pass the module names its body references as `avoid`.
- **Policy.** Use `Policy.wax` (`Names/WaxPolicy/Thms.lean`). Its validity is
  `Full.Identifier.isValid`: Unicode `XID_Start`/`XID_Continue`, as in the full syntax
  contract ([#7688](https://github.com/hiloopai/silmaril-lean/pull/7688)).
  `waxIsValid_suffix` proves that `_n` suffixes keep a name valid, since `_` and ASCII
  digits are identifier characters. `Policy.ascii` is a smaller proved instance.

### Guarantees (`Silmaril/Wasm/Wax/Full/Decompile/Names/Alloc/Thms.lean`), for every policy

- `length_assign`, `assign_nodup`, `assign_fresh`, `assign_valid` (for a valid default):
  there is one name per index, and the names are pairwise distinct, neither reserved nor
  avoided, and valid.
- `indexOf?_assign`, `getElem?_of_indexOf?`: index recovery. Since names are distinct,
  `indexOf?` is a left inverse of `i ↦ names[i]`, and it only answers with the index that
  has the name.
- `assign_getElem_of_fresh`: a candidate that is free when its turn comes is kept exactly.
- `freshen_not_mem`: freshening always succeeds. The suffixes `c_2 … c_{L+2}` are distinct
  because decimal notation is injective.
- `push_fresh`, `push_nodup`, `push_valid`, `depth?_getElem`: label names differ from every
  enclosing label, so a branch depth is recovered from the name.

### Limits

- Exact source names are not preserved in general. A name can be invalid, a keyword or a
  clash, and the names are only as faithful as the `name` section.
- Names are given in request order. Upstream first claims local source names; a caller
  gets the same effect by ordering the requests.
- `allocate` keeps the taken names in a list, so it is quadratic. A hash-set
  implementation proved equal can replace it if large modules need it.

## Checks

```sh
lake build --wfail Silmaril.Wasm.Binary.Names.Thms Silmaril.Wasm.Binary.Names.Tests \
  Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc.Thms \
  Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc.Tests
```
