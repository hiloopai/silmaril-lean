# Logical PML4 entry address and first read

The fixture pins the ACL2 8.7 translated
`PML4-TABLE-ENTRY-ADDR$INLINE` and extracts the first address/read
binders from the certified `IA32E-LA-TO-PA-PML4-TABLE` system-view
branch. The checker verifies the original binder expressions,
including state forwarding, against the parent digest in the pinned
closure.

On standard ACL2 objects, the standalone address helper returns zero
for bases that fail the 52-bit unsigned or alignment test. Otherwise
it inserts linear-address bits 47:39 into base bits 11:3. The parent
first applies the signed 48-bit address fix and clears the low 12 bits
of the 52-bit-fixed base. The resulting address and original state
are passed to the explicit `RM-LOW-64` function. The equation ends
at this read binder. Memory semantics, permission checks, the rest of
the PML4 walk, and the later levels remain open. All six step bindings
remain external.

The native probe substitutes CONS for the read to expose both supplied
arguments. It evaluates the original individual translated actuals
and the standalone address helper. Cases include signed boundaries,
oversized and misaligned bases, and malformed objects.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Tests'
```

Reproduce the fixture with pinned ACL2 8.7 SBCL and certificates built
with `X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_pml4_entry_address.py --checkout "$ACL2_CHECKOUT" --emit /tmp/pml4-entry-address.json
cmp /tmp/pml4-entry-address.json corpus/acl2/x86-pml4-entry-address/acl2-8.7.json
```
