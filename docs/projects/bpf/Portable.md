# A portable unsigned field read

[Portable.Thms](../../../Silmaril/Machine/BPF/Portable/Thms.lean) connects
[CO-RE relocation](Core.md), [BTF](BTF.md), [instruction encoding](ISA.md)
and the [Extended VM](Extended.md). The example reads `p->x` through R1
and returns it in R0. The source member is first in `S`. In the target
`S___v`, a new member `y` comes first, `x` moves to byte `n` and its
unsigned width grows from 32 to 64 bits.

For `n = 8`, the following C declarations illustrate the change.

```c
struct S     { uint32_t x; };
struct S___v { uint32_t y; uint64_t x; };
```

The same [source record](../../../Silmaril/Machine/BPF/Core/Layouts.lean)
always asks for the byte offset of member 0 by access string `0:0`.
CO-RE discovers the target by essential type name, finds member 1 by literal
name and changes the load width as well as its offset. For the little-endian
example the two complete programs are

| | Load | Exit |
| --- | --- | --- |
| Source | `61 10 00 00 00 00 00 00` | `95 00 00 00 00 00 00 00` |
| Target | `79 10 08 00 00 00 00 00` | `95 00 00 00 00 00 00 00` |

## What commutes

[Portable.Defs](../../../Silmaril/Machine/BPF/Portable/Defs.lean) exports
`relocateBytes` for a named section and arbitrary graph pair. It unpacks
raw slots, calls `Core.relocateSection` and serializes the result. `move`
specializes the input to the source program and extension. `execute` calls
`Extended.runBytes` on the whole stream starting from `Extended.initial`.

* `wire_image` gives the 16 bytes, including register order and offset bytes.
  `wire_move` proves that relocation produces exactly the target stream for
  every `n ≤ 32767` and either byte order.
* `FieldAt` relates readable memory bytes to an arbitrary 32-bit pattern.
  The source holds four bytes at `a`. The target holds its zero extension
  in eight bytes at `b + n`. Both spans are naturally aligned and end at
  or below the start of the reserved stack at 2³². The bases, other cells,
  packet contents and shared state may differ. `place_field` constructs
  such inputs in any background memory.
* `execute_read` proves byte reconstruction, exact effective address and
  successful execution. `field_read_commutes` combines the relocation and
  both executions. Each final state equals its own initialized state with
  PC 1 and R0 set to the zero-extended value. `observation_agrees` compares
  the stop reasons using the actual bytes returned by relocation.
* `missing_rejected` removes `x` while retaining the matching root.
  Relocation succeeds with a poison call. In this profile the decoder
  rejects the helper instruction before execution and preserves the entry state.

The VM uses the Linux v6.18 encoding profile, two steps, alignment checks,
optional families disabled and no external calls. An ordinary non-overlapping
target layout can use a positive multiple of eight for `n`. The formal offset
bound alone does not assert C layout validity. The proof covers a specific
family of decoded BTF graphs and a single unsigned read. It does not prove
C compilation, validity of all input blobs, correctness of the C loader or
equivalence for arbitrary programs, values outside u32 or kernel execution.

## Checks and sources

```sh
lake build --wfail +Silmaril.Machine.BPF.Portable.Thms +Silmaril.Machine.BPF.Portable.Checks
lake env leanchecker --fresh Silmaril.Machine.BPF.Portable.Checks
```

[Checks](../../../Silmaril/Machine/BPF/Portable/Checks.lean) exercises validated
BTF and extension round trips, both byte orders, distinct context addresses,
high-bit values and failures. On an independent target byte array, the
unpatched program returns `y = 3` and the relocated program returns
`x = 0xfedcba98`.

The reference is Linux v6.18 [libbpf relocation](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/relo_core.c)
and [BPF UAPI](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h).
[Core](Core.md#pinned-references) records the source hashes.
[RFC 9669 §3](https://www.rfc-editor.org/rfc/rfc9669.html#section-3),
[§4.3](https://www.rfc-editor.org/rfc/rfc9669.html#section-4.3) and
[§5.1](https://www.rfc-editor.org/rfc/rfc9669.html#section-5.1)
cover the wire format, exit and unsigned loads.

## Offline libbpf comparison

A little-endian host build of the pinned Linux sources matched every output
byte for offsets 8 and 264 and the missing field. Offset 32768 returned
`-ERANGE` in libbpf and `.outOfRange` in Lean. This exercises userspace
candidate search, relocation calculation and patching on the same serialized
inputs. The driver parses the extension and copies its single record from the
known fixture position. It checks the C layout at offset 8. The VM runs only
in Lean. This finite comparison is independent of the proofs.

<details>
<summary>Reproduce the four reference cases</summary>

Use a little-endian Linux host with a C compiler, Make, Python 3, pkg-config
and development headers for libelf and zlib. After the Lean build above,
set `tmp` to an empty absolute directory outside the checkout. Save the two
snippets there as `Export.lean` and `check.c`, then run the Bash commands from
the Lake project directory. Network access is needed only to obtain the
source archive. Nothing loads a program or BTF into the kernel.

```lean
module

public import Silmaril.Machine.BPF.BTF.Defs
public import Silmaril.Machine.BPF.Portable.Defs
meta import Silmaril.Machine.BPF.BTF.Defs
meta import Silmaril.Machine.BPF.Portable.Defs

public section
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Portable Core.Layouts

def emit (name : String) (data : Option BTF.Bytes) : IO Unit := do
  let some bs := data | throw (IO.userError name)
  IO.println ("static const unsigned char " ++ name ++ "[] = {" ++
    String.intercalate "," (bs.map toString) ++ "};")

def main : IO Unit := do
  emit "src" (BTF.encode .le source)
  emit "ext" (BTF.encodeExt .le metadata)
  emit "code" (some ((original .little).map UInt8.ofBitVec))
  for (key, g) in [("A", destination 8 8), ("B", destination 264 8),
                    ("C", noField), ("D", destination 32768 8)] do
    emit ("btf" ++ key) (BTF.encode .le g)
    match move .little g with
    | .ok bs =>
      if key == "D" then throw (IO.userError key)
      emit ("out" ++ key) (some (bs.map UInt8.ofBitVec))
    | .error .outOfRange => if key != "D" then throw (IO.userError key)
    | _ => throw (IO.userError key)
```

```c
#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "btf.h"
#include "relo_core.h"
#include "libbpf_internal.h"
#include "data.h"

static void check(const unsigned char *raw, size_t size, const unsigned char *expected)
{
    struct btf *local = btf__new(src, sizeof(src)), *target = btf__new(raw, size);
    struct btf_ext *x = btf_ext__new(ext, sizeof(ext));
    struct bpf_core_relo r;
    struct bpf_core_cand_list pool = {0};
    struct bpf_core_spec scratch[3];
    struct bpf_core_relo_res res;
    struct bpf_insn slots[2];
    assert(local && target && x);
    assert(sizeof(ext) == 60 && sizeof(r) == 16 && sizeof(code) == sizeof(slots));
    memcpy(&r, ext + 44, sizeof(r)); /* sole record after header, size and group */
    memcpy(slots, code, sizeof(code));
    assert(r.insn_off == 0 && r.kind == BPF_CORE_FIELD_BYTE_OFFSET);
    struct bpf_core_cand root = {local, r.type_id};
    const char *name = btf__name_by_offset(local, btf__type_by_id(local, root.id)->name_off);
    assert(!bpf_core_add_cands(&root, bpf_core_essential_name_len(name), target, "S", 1, &pool));
    assert(!bpf_core_calc_relo_insn("p", &r, 0, local, &pool, scratch, &res));
    int err = bpf_core_patch_insn("p", slots, 0, &r, 0, &res);
    if (expected) {
        assert(!err && !memcmp(slots, expected, sizeof(code)));
        for (size_t i = 0; i < sizeof(code); ++i) printf("%02x", expected[i]);
        puts("");
    } else {
        assert(err == -ERANGE);
        puts("ERANGE");
    }
    free(pool.cands);
    btf_ext__free(x);
    btf__free(target);
    btf__free(local);
}

int main(void)
{
    _Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little-endian host");
    struct S { uint32_t x; };
    struct S___v { uint32_t y; uint64_t x; };
    _Static_assert(sizeof(struct S) == 4 && offsetof(struct S, x) == 0, "source");
    _Static_assert(sizeof(struct S___v) == 16 && offsetof(struct S___v, x) == 8, "target");
    _Static_assert(sizeof(outA) == 16 && sizeof(outB) == 16 && sizeof(outC) == 16, "slots");
    check(btfA, sizeof(btfA), outA);
    check(btfB, sizeof(btfB), outB);
    check(btfC, sizeof(btfC), outC);
    check(btfD, sizeof(btfD), NULL);
}
```

```bash
set -eu
: "${tmp:?Set tmp to an absolute scratch directory containing Export.lean and check.c}"
lake env lean --run "$tmp/Export.lean" > "$tmp/data.h"
cd "$tmp"
curl -fsSLo linux.tar.xz https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-6.18.tar.xz
echo '9106a4605da9e31ff17659d958782b815f9591ab308d03b0ee21aad6c7dced4b  linux.tar.xz' |
  sha256sum -c -
tar -xf linux.tar.xz linux-6.18/tools/{lib/bpf,include,arch,build,scripts} \
  linux-6.18/scripts/bpf_doc.py linux-6.18/include/uapi/linux/bpf.h
d=linux-6.18/tools
make -s -C "$d/lib/bpf" -j4 BUILD_STATIC_ONLY=1
cc -std=gnu11 -O2 -I"$d/lib/bpf" -I"$d/include" -I"$d/include/uapi" \
  check.c "$d/lib/bpf/libbpf.a" -lelf -lz -o check
./check
```

</details>
