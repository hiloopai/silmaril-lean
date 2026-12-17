# Persistent logical TLB writer

The exporter checks the certified ACL2 8.7 public `!TLB` wrapper and
the translated `!TLB$A` implementation. The latter calls
`XW :TLB NIL value state`. The checker matches the full element-fix
dispatcher digest to the pinned closure and verifies its `:TLB`
arm. That arm calls `TLB-FIX`, which preserves a value accepted by
`TLBP` and returns `:TLB` otherwise. The same marker is the
persistent field default.

The Lean proof uses the existing total `TLBP`, `XW`, repair,
ordered update and reconstruction equations. The equations range
over all standard ACL2 objects. They include malformed cache values,
default deletion and preservation of the bad part of a repaired
state. The checked table specializes the element fix for this field.
The persistent writer and its equations are independent of the
page walk, the key binder, and the live stobj implementation.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Tests'
```

Reproduce the fixture from the pinned ACL2 8.7 SBCL checkout with
certificates built with `X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_tlb_writer.py --checkout "$ACL2_CHECKOUT" --emit /tmp/tlb-writer.json
cmp /tmp/tlb-writer.json corpus/acl2/x86-tlb-writer/acl2-8.7.json
```
