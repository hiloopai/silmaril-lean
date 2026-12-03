# Logical PML4 entry fields and next-call arguments

The fixture pins the ACL2 8.7 PML4 walk and the nine logical field
readers, wrappers and fixes used by this projection. Both generated
entry fixes apply `LOGHEAD 64` on every standard ACL2 object. The
checked readers then select bits 2, 1 and 63 and the 40-bit PDPT
address at bit 12. The continuation shifts that last field by 12.

The first projected call receives the supplied linear address,
entry and input state with the three decoded fields and the eight
original control arguments. The second projection takes the
permission result as an ordinary object. If `MV-NTH 0` is NIL, it
passes the decoded base, fields and controls to the PDPT call with
`MV-NTH 2` of that result. A non-NIL flag returns a supplied
projection result. The permission function, original fault branch,
marking and writes, PDPT implementation, and rest of the walk
remain outside these equations.

The source exporter follows the certified translated binders. The
default checker matches the compact projection and its generated
Lean source. Native field observations include malformed entries
and width boundaries. Lean call-capture regressions cover argument
order, a changed state, non-NIL integer zero, and a dotted result.
The six step bindings remain external.

```sh
python3 -I tools/acl2-x86isa/check_pml4_entry_fields.py
python3 -I tests/acl2/check_pml4_entry_fields.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Tests'
```

Use the pinned ACL2 8.7 SBCL checkout and certificates built with
`X86ISA_EXEC=nil` to regenerate the fixture.

```sh
python3 -I tools/acl2-x86isa/check_pml4_entry_fields.py --checkout "$ACL2_CHECKOUT" --emit /tmp/pml4-entry-fields.json
cmp /tmp/pml4-entry-fields.json corpus/acl2/x86-pml4-entry-fields/acl2-8.7.json
```
