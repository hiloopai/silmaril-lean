# Checked state and operation sites in SQLite

The [site syntax](../../../Silmaril/Semantics/StateOps/Defs.lean) records accesses as
declaration keys with byte offsets, widths and read/write direction. A layout
supplies declaration extents and storage bindings independently. The caller's
ABI belongs to the site. An optional imported operation has its own ABI, effect
row, contract ID and capability ID. Its open port preserves the caller and site
with `target := none` through the existing
[CallComponent API](../../../Silmaril/Semantics/CallComponent/Defs.lean).

An adapter chooses site keys and storage coordinates. An ELF adapter can use
link-time virtual addresses and byte offsets. An IR with explicit globals can
use instruction indices and coordinates such as a global index and byte offset.
The checker compares the adapter's projected accesses and transfer kind to the
placed footprint of the claim. A missing projection leaves the site unchecked.
ABI, effects, contract and capability are supplied by the spec and interpreted
by the model. Distinct declaration keys carry no disjointness guarantee.

## Pinned evidence

The fixture uses the repository's [SQLite 3.54.1 default x86-64 O2 library](../../../corpus/elf/sqlite/x86_64/libsqlite3.so).
Its SHA-256 is `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`.
The [build receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) records GCC
14.2, `-fPIC` and `SQLITE_THREADSAFE=1`. This profile includes shared-cache and
mutex support. The [ELF theorems](../../../Silmaril/Elf/Corpus/SqliteStateOps/Thms.lean)
check both function symbol rows and executable spans, and the local
`sqlite3Config` object row at `0x10f5c0` with extent 440 in section 23 (`.data`).

| Covered site | Mechanical observation | Source / spec interpretation |
| --- | --- | --- |
| `sqlite3_enable_shared_cache` at `0x11730` | `89 3d d6 df 0f 00` stores 4 bytes from `EDI` at next RIP plus `0xfdfd6`, or `0x10f70c` | `sqlite3Config.sharedCacheEnabled` at offset `0x14c`. Source ABI is SysV `int(int)`. The remaining instructions zero `EAX` and return. |
| `sqlite3_mutex_enter` at `0xff55` | `ff 25 e5 f6 0f 00` reads 8 bytes at next RIP plus `0xff6e5`, or `0x10f640`, then tail-transfers to that value | The slot is `sqlite3Config.mutex.xMutexEnter` at offset `0x80`. The wrapper and callback use SysV `void(sqlite3_mutex*)`. The operation proposes the `mutex.acquire` effect, contract `sqlite/mutex-enter/v1` and capability `sqlite/live-mutex/enter`. |

The [pinned C source](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
gives the member names and prototypes. The guards at `0xff50` and `0xff53`
test `RDI` and branch to the return on null. The ELF has no relocation writing
either field or either covered function span. The mutex slot is zero in the
file. `sqlite3MutexInit` installs the default or no-op methods when appropriate,
and `SQLITE_CONFIG_MUTEX` can supply an application table. The transfer is
through mutable data, with an open target set. The ELF's separate
`R_X86_64_JUMP_SLOT` for `pthread_mutex_lock@GLIBC_2.2.5` is at `0x10f558`.
The ABI planner check establishes
the register layout for the reviewed prototypes. The binary's symbol and
instruction checks establish the literal identities, addressing and operand
widths. See the [SQLite mutex API](https://sqlite.org/c3ref/mutex_alloc.html)
and the [configuration method table](https://sqlite.org/c3ref/mutex_methods.html).

## Executable interpretation

[Conditional soundness](../../../Silmaril/Semantics/StateOps/Thms.lean) composes two
refinements in the existing `Function.Effects.Summary` relation. The first
connects executable observations to a recognized footprint. The second
interprets that footprint against the site's independently chosen contract.
Both use entry obligations supplied by the model for placement, aliasing,
synchronization, reentrancy, concurrency, dynamic resolution, ownership, ABI
and capability. The theorem applies to the observations the model includes.
When an adapter needs guarantees about faulting paths, progress or all sites in
a region, its execution and coverage evidence must include them.

The shared-cache adapter instantiates this theorem for one
`X86.Ext.Wire.step`. It assumes code loaded at the pinned addresses, entry RIP
and write permission. The byte frame installs the low 32 bits of `RDI` in
little-endian order, preserving mappings and all bytes outside the four-byte
interval. The model takes a single sequential machine step on a byte map.
Memory permissions supply its write authority, and richer ownership or
interference policies belong to clients interpreting this step. The store
certificate ends before the zero-result and return instructions.

The mutex certificate covers the decoded tail instruction and leaves an open
port. A client interpreting that port needs a live mutex authorized for this
caller, the appropriate recursion and ownership policy, and a stably installed
executable target with the callback ABI. The resolution adapter must connect
the runtime slot value and the preserved argument and stack state to handler
entry. A separate handler proof must establish the contract under the chosen
synchronization, reentrancy and concurrency model. Both fixtures use link-time
coordinates. Relocated execution needs its own placement argument.

## DASL records and effects

1. Keep the existing [call graph v1](../../dasl-call-graph.md) for call coverage.
   For an x86 model projecting this tail site, its row has kind `tail`, site
   `000000000000ff55`, caller `va:000000000000ff50`, mode `open`, and an empty
   hint list. Bind the graph to the artifact digest, model and scope. Any
   claimed prefix coverage still needs a model-specific witness.
2. Put state and operation metadata in a companion versioned record keyed by
   the same provenance and site ID. Use separate declaration and binding rows
   keyed by declaration ID, and retain direction, offset and byte width on
   accesses. Keep the caller ABI, imported ABI, effect row, contract version
   and required capability as explicit fields. A future decoder can check
   canonical order, uniqueness and reference integrity before using
   `Site.check` to compare concrete footprints. This contribution uses Lean
   records for the overlay.
3. Project `Site.openPort` into the existing call-component cut using a unique
   port name per origin. In
   [FunctionBag](https://github.com/hiloopai/silmaril-lean/pull/5652) the
   projected cut, abstract symbol name, imported ABI and effects fill
   `Import.cut`, `symbol`, `abi` and `effects`. Use the bag's caller identity
   for the node key. Carry contract and capability metadata at the same
   site key and keep uncovered material in the bag's residual. The finite
   binding checker requires an exact target, so the open SQLite port needs
   resolution and coverage evidence before it can be supplied as an exact
   binding.
4. Use the existing [effect envelope](../../../Silmaril/Semantics/Region/Effects/Defs.lean)
   for may-effects. Map modeled observations to effect atoms and order sets
   by inclusion, with union for alternative-path upper bounds. A modeled
   unknown handler can contribute top until separately interpreted. The
   written `mutex.acquire` row is an input to that interpretation and the
   tail boundary can be observed even when handler effects remain unknown.
   A page-table operation in another IR can use the same typed import with
   its own model and capability policy.

## Replay

From the repository root with the pinned Lean toolchain:

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteStateOps.Checks
for replay in Silmaril.Proofs.Semantics.StateOps.Soundness \
    Silmaril.Proofs.Elf.Corpus.SqliteStateOps.Execution \
    Silmaril.Elf.Corpus.SqliteStateOps.Thms \
    Silmaril.Elf.Corpus.SqliteStateOps.Checks; do
  SILMARIL_REPLAY_MODULE="$replay" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit
done
```

The fixture rejects wrong widths, directions and storage addresses,
out-of-bounds accesses, mismatched callers, interior addresses and omission of the
recognized open transfer. Changing a spec contract label leaves the footprint
check result unchanged.

For a native audit of profile, layout and relocation destinations:

```sh
elf=corpus/elf/sqlite/x86_64/libsqlite3.so
sha256sum "$elf"
objdump -d --disassemble=sqlite3_enable_shared_cache "$elf"
objdump -d --disassemble=sqlite3_mutex_enter "$elf"
readelf -Ws "$elf" | grep -E 'sqlite3(Config|_enable_shared_cache|_mutex_enter)$'
# Expect no matching relocation destinations.
! readelf -Wr "$elf" | grep -E '^0000000000(10f64[0-7]|10f70[c-f]|01173[0-8]|00ff5[0-9a-f]|00ff60) '
readelf -Wr "$elf" | grep 'pthread_mutex_lock@'
# The pinned writable PT_LOAD has equal file and virtual offsets here.
od -An -tx1 -j $((0x10f640)) -N 8 "$elf"
printf '%s\n' '#include "sqlite3.c"' \
  '_Static_assert(sizeof(struct Sqlite3Config) == 440, "config size");' \
  '_Static_assert(offsetof(struct Sqlite3Config, sharedCacheEnabled) == 0x14c, "shared cache offset");' \
  '_Static_assert(sizeof(((struct Sqlite3Config *)0)->sharedCacheEnabled) == 4, "shared cache width");' \
  '_Static_assert(offsetof(struct Sqlite3Config, mutex.xMutexEnter) == 0x80, "mutex slot offset");' \
  '_Static_assert(sizeof(((struct Sqlite3Config *)0)->mutex.xMutexEnter) == 8, "mutex slot width");' | \
  gcc -I corpus/sqlite/upstream/sqlite-amalgamation-3540100 -DSQLITE_THREADSAFE=1 -x c -fsyntax-only -
```
