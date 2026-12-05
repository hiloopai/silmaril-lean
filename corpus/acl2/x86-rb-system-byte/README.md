# ACL2 8.7 length-one system-view read continuation

The certified translations of `X86ISA::LAS-TO-PAS/4` and
`X86ISA::RB/4` come from `machine/linear-memory.lisp` at ACL2
commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`, with
`X86ISA_EXEC=nil`. The checker compares their complete signatures
and translated body digests against the pinned closure. For RB it
projects the branch selected when APP-VIEW yields NIL.

The count-zero LAS-TO-PAS equation returns `(NIL NIL state)`.
Count one checks the original canonical test, calls the supplied
IA32E-LA-TO-PA function, and uses the count-zero equation when that
call succeeds. The checked result preserves the returned flag and
state. A successful translation yields a singleton address list.

The RB continuation reads the three translated multiple-value slots.
On error it returns the actual flag, zero, and the translation's
state. On success it passes the address list and that same state to
the supplied physical-read function, and returns its value with
the state. All these equations use standard ACL2 objects, including
malformed translation tuples and non-NIL flags other than T.

The result is conditional on the supplied address-translation and
physical-read functions. The remaining source obligations are
IA32E-LA-TO-PA and READ-FROM-PHYSICAL-MEMORY on the reachable
singleton address list. The latter needs the native NIL base case
and the one MEMI read and byte assembly. The six step bindings
remain external.

Run the source checks, mutations, strict Lean and axiom audit with

```sh
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Tests'
```

For native reproduction, use the pinned certified SBCL checkout.
The observations supply translation tuples and a physical-read
function that returns its two arguments, allowing the original
state threading and argument order to be checked.

```sh
python3 -I tools/acl2-x86isa/check_rb_system_byte.py \
  --checkout /path/to/acl2-8.7 --emit /tmp/rb-system-byte.json
cmp /tmp/rb-system-byte.json corpus/acl2/x86-rb-system-byte/acl2-8.7.json
```
