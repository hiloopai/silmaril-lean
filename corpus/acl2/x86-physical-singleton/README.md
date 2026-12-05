# ACL2 8.7 singleton physical-memory fold

The fixture exports the exact certified
`X86ISA::READ-FROM-PHYSICAL-MEMORY/2` signature and body from
`machine/linear-memory.lisp`. It uses ACL2 commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The checker ties the body and signature to the pinned closure.

The Lean base equation checks the logical ENDP branch on any
atomic address object, including NIL. The cons equation checks the
actual CAR and CDR calls, the public MEMI reader, and the recursive
result's use in ASH and BINARY-LOGIOR. A cons with an atomic tail
uses the checked terminal equation, so the singleton result is
`(BINARY-LOGIOR (MEMI address state) 0)`. The equation covers
arbitrary standard ACL2 addresses and states and permits dotted
atomic tails. It reuses the checked total public and abstract
MEMI reader equations.

The bounded source evaluation covers the singleton list produced
by successful length-one LAS-TO-PAS. This result supplies the
physical-value equation for that branch of RB. The logical
IA32E-LA-TO-PA equation remains an explicit prerequisite.
The proof covers the atomic and singleton cases. Admission of the
general recursive fold and the full read path are separate.
The step frontier has six bindings.

Run strict Lean, source comparison, mutations and the axiom audit
with

```sh
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Tests'
```

For native reproduction, use the pinned certified SBCL checkout.
The observations evaluate the logical fold with the exported
atomic-tail base result at the recursive call. They cover malformed
addresses and records, dotted tails, defaults and byte boundaries.

```sh
python3 -I tools/acl2-x86isa/check_physical_singleton.py \
  --checkout /path/to/acl2-8.7 --emit /tmp/physical-singleton.json
cmp /tmp/physical-singleton.json corpus/acl2/x86-physical-singleton/acl2-8.7.json
```
