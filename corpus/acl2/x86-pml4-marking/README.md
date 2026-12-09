# Logical PML4 entry marking write

The certified ACL2 8.7 PML4 definition uses the same translated
`WM-LOW-64(address, SET-ACCESSED-BIT(entry), state)` call in both
marking arms. The fixture checks its identity with the existing
logical physical writer proof in `PeripheralWrite`.

The newly checked generated setter uses BFIX on its bit input
and the 64-bit page-table entry fix on the old entry before
installing one bit at offset 5. The public wrapper supplies bit
one. The two marking guards use the checked bits 0 and 5 of the
same fixed entry. The binder theorem composes these meanings with
the existing logical writer for arbitrary standard objects.

The surrounding source uses an explicit marking-view value and takes
the input state and entry from their respective prior binders.
Permission, the PDPT walk, and the rest of the paging walk remain
outside this equation. The six external step bindings remain open.

Pml4MarkingCalls.calls builds Pml4Walk.Calls whose PAGE-PRESENT,
ACCESSED-BIT and SET-ACCESSED-BIT are these checked projections. The
entry-address, permission and PDPT calls stay supplied. Its theorems
state the #7398 markAccessed and faultReturn projections through the
pinned PAGE-PRESENT, ACCESSED-BIT and marking write sources, and the
write through the pinned WM-LOW-64 source.

Native observations use small persistent record objects. They cover
the generated bit fix, packed-entry fixes, malformed inputs, and
the stored state returned by the original physical write call.
Reproduce with ACL2 8.7 SBCL and certificates built using
`X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_pml4_marking.py
python3 -I tests/acl2/check_pml4_marking.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Tests'
python3 -I tools/acl2-x86isa/check_pml4_marking.py --checkout "$ACL2_CHECKOUT" --emit /tmp/pml4-marking.json
cmp /tmp/pml4-marking.json corpus/acl2/x86-pml4-marking/acl2-8.7.json
```
