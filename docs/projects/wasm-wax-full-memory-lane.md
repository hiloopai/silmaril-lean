# Wax full typing and lowering: the memory lane

This is the memory lane of T6/T8 in [Wax full lowering](wasm-wax-full-lowering.md). It
elaborates and lowers the memory, table, segment, atomic and SIMD memory operations of
[Wax](https://github.com/ocsigen/wax) `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

## Modules

| Module | Contents | Upstream |
| --- | --- | --- |
| `Full.Elab.Memory.Defs` | `Env` (memories, tables, data and element segments); the method tables `Scalar`, `Family`, `SimdKind`; immediate checks; `elab?`, `elabCast?`, `atomicNarrowLoad?` | `typing.ml`: `type_mem_method_call`, `type_atomic_method_call`, `type_simd_mem_method_call`, `type_mem_mgmt_call`, `type_table_mgmt_call`, the table arms of `type_aggregate_access`, `drop` and `atomic::fence` in `call_instruction`/`type_path_intrinsic_call`; `atomics.ml`; `simd.ml` `mem_method` |
| `Full.Compile.Lower.Memory.Defs` | The immediate maps `memArg`, `scalarInstr`, `atomicOp`, `simdInstr` and their inverses; `lower?`, `lowerCast?` | `to_wasm.ml`: the `StructGet` arms on memory, table and segment receivers, `TableGet`/`TableSet`, the narrow-load arms of `Cast`, `atomic_op`, `memarg_of_labels` |
| `Full.Compile.Lower.Memory.Thms` | Laws (below) | — |
| `Full.Compile.Lower.MemoryTests` | End-to-end golden and rejection tests | — |

## Surface forms

| Form | Target |
| --- | --- |
| `m.load8/16(p) as iN_s/u`, `m.load32(p) as i64_s/u` | `iN.load8/16/32_s/u` |
| `m.load32/64/f32/f64(p)` | `i32/i64/f32/f64.load` |
| `m.store8/16/32(p, v)` | `i32.store8/16`, `i32.store` (`v : i32`); `i64.store8/16/32` (`v : i64`) |
| `m.store64/f32/f64(p, v)` | `i64/f32/f64.store` |
| `m.atomic_load8/16(p) as iN_u`, `m.atomic_load32(p) as i64_u` | `iN.atomic.load8/16/32_u` |
| `m.atomic_load32/64(p)` | `i32/i64.atomic.load` |
| `m.atomic_storeW(p, v)`, `m.atomic_rmw_OPW(p, v)`, `m.atomic_rmw_cmpxchgW(p, e, r)` | the `i32` or `i64` operation, picked by `v`'s type |
| `m.atomic_wait32/64(p, e, t)`, `m.atomic_notify(p, n)`, `atomic::fence()` | `memory.atomic.wait32/64`, `memory.atomic.notify`, `atomic.fence` |
| `m.loadv128/load8x8_s/…/load64_zero(p)`, `m.loadW_splat(p)`, `m.storev128(p, v)` | `v128.load*`, `v128.loadW_splat`, `v128.store` |
| `m.loadW_lane(p, v, lane: k)`, `m.storeW_lane(p, v, lane: k)` | `v128.loadW_lane k`, `v128.storeW_lane k` |
| `m.size()`, `m.grow(n)`, `m.fill(d, v, n)`, `m.copy(d, s, n)` | `memory.size/grow/fill`, `memory.copy m m` |
| `m.copy(src, d, s, n)`, `m.init(seg, d, s, n)`, `seg.drop()` | `memory.copy m src`, `memory.init m seg`, `data.drop`/`elem.drop` |
| `t.size()`, `t.grow(v, n)`, `t.fill(d, v, n)`, `t.copy([src,] d, s, n)`, `t.init(seg, d, s, n)` | `table.size/grow/fill/copy/init` |
| `t[i]`, `t[i] = v` | `table.get`, `table.set` |

The immediates are labelled: `offset:` and `align:`, plus `lane:` on lane accesses.
`align` defaults to the access's natural alignment and `offset` to `0`. A memory64
offset is kept whole. Memory, table and segment indices stay the source names
(symbolic text indices), and a two-index instruction has destination before source.

## Interface with the dispatcher

The lane follows the lane API of `Elab.Lane`/`Lower.Lane` and changes no shared module:

```lean
Elab.Memory.lane : ElabLane          -- name "memory"
Lower.Memory.lane : LowerLane        -- name "memory"
```

`Elab.Memory.lane` runs `elab?` on the memory-lane forms, then `elabCast?` on a cast of a
narrow memory read. Reference subtyping (table element types, `check_elem_subtype`) comes
from the dispatcher's shared `Hooks.refs` (lane interface v2: the gc lane's relation). It reads the memories, tables and segments from `ModuleEnv`
(`Env.ofModule`), and declines before changing any state. Elaboration records each
receiver's and segment's kind in the typed tree, as a static node
`.path ⟨"<memory>", _⟩ m` (also `<table>`, `<data>`, `<elem>`; the `<` keeps it apart from
any source path), with local shadowing already decided. `Lower.Memory.lane` reads that kind,
so the lowering needs no module environment. It runs `lower?`, then `lowerCast?` on a cast.
The pure parts (`elab?`, `lower?`, `lowerCast?`) also stay usable on their own.

**Registration order.** The memory lane comes after the numeric methods and before the
SIMD, gc, handlers and calls lanes. It must come before the gc lane, which takes every
`a[i]` and array `fill`/`copy`/`init`, and before the calls lane of #7746, which takes
every method call no other lane claims. Upstream's `call_instruction` tries memory,
table and segment receivers first. Since `a337b217` the core offers `as` to the lanes
before its own conversion, so the fused narrow loads go through the dispatcher.

## Hints

None of the lane's instructions is a conditional branch, a call or a control
instruction. Upstream's `Validation.check_hints` therefore rejects a branch, frequency
or call-target hint on any of them, and the lowering reports it with upstream's message
instead of dropping it (`checkNoHints`). For a fused narrow load, the dispatcher passes
the cast node's hints to `lowerCast?`. Upstream rejects a hinted cast during typing,
with the wording "A frequency hint …"; the bodies accepted and rejected are the same.

## Laws (`Lower.Memory.Thms`)

- `Scalar.ofName?_name`, `Family.ofMethodName?_methodName`, `SimdKind.ofName?_name`: each
  method table reads its own spellings back.
- `spellings_disjoint`: the scalar, atomic, SIMD and management spellings are pairwise
  distinct, so the dispatch order does not change which form a name denotes.
- `scalarOf?_scalarInstr`, `familyOf_atomicOp`, `simdOf?_simdInstr`, `memArg_labels`:
  the lowering is lossless on immediates. From the instruction one can recover:
  - the method;
  - the memory index and the memarg;
  - the lane;
  - for a narrow store, the `i32`/`i64` choice.
- `opcode?_atomicOp`: every atomic operation the lowering produces exists in the
  threads opcode table. `AtomicOp` can also represent operations that do not exist.
- `natural_valid`: every default alignment is a power of two at most 16.

## Evidence

`Lower.MemoryTests` runs the shared dispatcher (`Elab.elabWith`/`Lower.lowerWith`) with
the lanes in the registry order of #7730 (control, numeric methods, memory, handlers,
direct calls). It lowers the 34 functions of `tests/wax-full/memory/memory.wax` and
checks them against the reference compiler. For each function it:
1. elaborates and lowers the function;
2. resolves the names by position;
3. encodes the body with `Binary.Encode`;
4. compares the bytes with the reference compiler's.

The fixture covers:
- every scalar width;
- memory64 addresses and a 2³² offset;
- `_` and hex literals in immediates;
- flexible literals settled by a store (`5000000000` gives `i64.store8`);
- the fused narrow and atomic narrow loads;
- bulk memory and table operations across distinct memories and tables, including
  `i64`-to-`i32` copies;
- segment drops;
- every atomic family kind and the fence;
- the SIMD memory forms with lanes;
- a local that shadows a memory name.

Every memory, table and segment the fixture uses is at a nonzero index. More tests
check the symbolic output: the names are kept, and the operand order is destination
before source. Thirty-one bodies are rejected. `tests/wax-full/memory/reject/` holds
one file per case, and the reference compiler rejects each with the matching
diagnostic. The cases are:
- alignments;
- offsets;
- lanes;
- positional, unknown, duplicate and non-literal immediates;
- address, value, cmpxchg and element types;
- wrong segment and receiver kinds;
- a nullable table copied into a non-nullable one;
- arity;
- a shadowed receiver;
- a bare narrow load;
- a signed atomic narrow load;
- a narrow load cast to a plain or float type;
- a branch or frequency hint on a load, on `atomic::fence()` or on a fused narrow load.

```sh
tests/wax-full/memory/check.sh path/to/wax-linux-x86_64 path/to/wasm-tools
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/memory/memory.wax
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Lower.MemoryTests \
  Silmaril.Wasm.Wax.Full.Compile.Lower.Memory.Thms
```

The first command checks that the fixture compiles and validates
(`wasm-tools validate --features all`, 1.264.0), and that every rejection case is
rejected. The second prints the golden bytes. The `v0.3.0` release binary used has
SHA-256 `b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed`, the value in
the release's `SHA256SUMS`.

## Limits

These are upstream limitations, and the lane keeps them:
- A narrow load has no type of its own (`i8`/`i16`) until a cast gives it one. There is
  no signed atomic narrow load, since Wasm has none.
- A double cast `(m.load8(p) as i32_s) as i64_s` is not fused. It is the default cast's
  pair of instructions.
- The segment operand of `init` is looked up without the local-shadowing check that
  receivers get.
- The pre-0.3 positional immediates are rejected.

Outside this lane's scope: the SIMD **value** intrinsics. That is, `v128::const_<shape>`,
`v128::bitselect` (`type_simd_free_intrinsic_call`) and the vector-op methods such as
`v.add_i32x4(w)` (`type_simd_vector_op_call`), and the numeric methods `x.rotl(y)` and
`x.sqrt()`. They are not memory accesses, and `elab?` returns `none` for them. Their
owner is being settled on #7730.

These are not implemented here yet:
- **Registration** in `Elab.Registry`/`Lower.Registry` belongs to the integrator. The tests
  run the shared dispatcher with the lanes in the registry's order and the memory lane in
  its slot.
- **Whole-module goldens.** `Lower.Module` handles memories, but its registries do not
  include this lane yet, and tables, data and element segments are not lowered yet.
- **Reference subtyping.** A table element value and `check_elem_subtype` use the
  dispatcher's shared relation (`Hooks.refs.sub`, the gc lane's) when it answers. Without it, only equal heap types (compared by name, not by
  source location) with nullability widening are decided. Any other reference
  subtyping is reported as the gc lane's, never accepted. Likewise, a struct or array
  literal does not take its type from the table's element type (gc lane).
- **Stack holes.** `_` as an operand is the locals lane's. The atomic value check
  already pins an `unknown` operand to a flexible integer, as upstream does.
- **Error recovery.** The first error aborts. Upstream reports every error, but it
  accepts and rejects the same bodies.
