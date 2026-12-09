# Logical PML4 return slices

The fixture pins the ACL2 8.7 translated `IA32E-LA-TO-PA-PML4-TABLE/11`.
The two equations start at the original permission-fault arm and
at the original PDPT result binder. They use total ACL2 MV-NTH,
truth and list construction on arbitrary standard objects.

The fault arm forwards the permission result's value and state.
It returns `(PAGE-FAULT value state)` with a write-updated state
only when marking is non-NIL, the initial entry is present, and
its accessed bit is zero. The post-PDPT arm rereads at the original
entry address in the state from the PDPT result. Marking uses this
reread even when the lower stage returned a fault. The lower flag
is returned with zero for a non-NIL flag. A NIL flag preserves the
exact lower physical value. The translated type annotation does
not fix that value. Both branches return the resulting state.

The equations accept independent field/read/write functions. The
permission and PDPT calls supplying their result objects are outside
the two slices. The six external step bindings remain open.

The native probe substitutes transparent functions to observe the
read/write arguments without allocating an x86 array. Its cases
cover absent and already-accessed entries, integer-zero truth,
writes on either returned flag, state forwarding and malformed
results. Use pinned ACL2 8.7 SBCL with certificates built using
`X86ISA_EXEC=nil` to regenerate the fixture.

```sh
python3 -I tools/acl2-x86isa/check_pml4_returns.py
python3 -I tests/acl2/check_pml4_returns.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Tests'
python3 -I tools/acl2-x86isa/check_pml4_returns.py --checkout "$ACL2_CHECKOUT" --emit /tmp/pml4-returns.json
cmp /tmp/pml4-returns.json corpus/acl2/x86-pml4-returns/acl2-8.7.json
```
