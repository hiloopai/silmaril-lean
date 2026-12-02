# ACL2 8.7 length-one application-view byte read

The fixture uses ACL2 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`
with `X86ISA_EXEC=nil`. It validates the certified translations of
`RML08`, `RB`, `RB-1`, `RVM08$INLINE`, and `N48$INLINE`.
The length-one `RB` call comes from the logical `RML08` body in
`machine/linear-memory.lisp`. The checker validates each complete
signature and translated body digest against the pinned closure.

The Lean equation for `RVM08` uses the checked total `MEMI` reader
and the 48-bit index projection. `RB-1` keeps its own error symbol,
returns zero on a noncanonical address, and preserves the state.
Its count-one success path uses the first byte and the zero high-byte
contribution. The proof discharges the single recursive call by the
checked count-zero equation on every standard ACL2 object.

The `RB` view projection supplies the system-view result explicitly.
When the checked `APP-VIEW` reader yields a true object, its result
is the concrete error, value and state triple for count one. The
system-view path still needs the length-one `LAS-TO-PAS` equation and
the physical-memory fold, including address translation errors and
the resulting state. The step frontier still has six bindings.

Run source and mutation checks, strict Lean and the axiom audit with

```sh
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Tests'
```

Native reproduction uses the pinned certified SBCL ACL2 checkout.
The observations evaluate the logical terms with one unfolding and
the actual count-zero result. They cover both signed boundaries,
off-guard addresses, sparse and malformed records, bad tails, and
the supplied system-view result.

```sh
python3 -I tools/acl2-x86isa/check_rb_app_byte.py \
  --checkout /path/to/acl2-8.7 --emit /tmp/rb-app-byte.json
cmp /tmp/rb-app-byte.json corpus/acl2/x86-rb-app-byte/acl2-8.7.json
```
