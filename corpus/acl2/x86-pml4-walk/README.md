# Logical PML4 walk and marking-view binder

The pinned ACL2 8.7 source includes the full translated
IA32E-LA-TO-PA-PML4-TABLE body and the two MARKING-VIEW readers.
The public reader calls MARKING-VIEW$A, which calls the checked
persistent XR with the keyword MARKING-VIEW and NIL index.
The field accepts Boolean values and defaults to T. Rejected
record encodings therefore read T.

Lean checks the reader equations and the original MARKING-VIEW?
binder on all standard Objects. The unified equation composes
the certified prelude with the landed permission-call, next-call
and return projections. The prelude reads marking view from the
incoming state. The return projections use the states from the
supplied results. The proof also reuses the landed physical read,
write, address fixes and APP-VIEW test. It leaves six functions
explicit: the entry-address helper, three marking-field
operations, permission and the PDPT walk. The proof installs no
step binding. Direct evaluation of the full translated parent as
one Lean term remains outside this proof.

The native exporter records the original binder on small
persistent objects, including malformed records and off-guard
field values. Kernel tests also exercise the unified logical
pipeline's application-view, permission-fault and PDPT return paths
with supplied call results. Regenerate with pinned ACL2 8.7
SBCL and certificates built using X86ISA_EXEC=nil.

```sh
python3 -I tools/acl2-x86isa/check_pml4_walk.py
python3 -I tests/acl2/check_pml4_walk.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Tests'
python3 -I tools/acl2-x86isa/check_pml4_walk.py --checkout "$ACL2_CHECKOUT" --emit /tmp/pml4-walk.json
cmp /tmp/pml4-walk.json corpus/acl2/x86-pml4-walk/acl2-8.7.json
```
