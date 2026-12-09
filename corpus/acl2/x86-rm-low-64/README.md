# Logical little-endian physical read

The pinned ACL2 8.7 machine closure supplies the translated signatures
and body digests of `X86ISA::RM-LOW-64/2` and
`X86ISA::RM-LOW-32$INLINE/2` from `machine/physical-memory.lisp`.
Lean checks both equations for every standard ACL2 address and state
object using the existing total `APP-VIEW` and `MEMI` readers.

Application view returns integer zero. The system-view bodies `IFIX`
the address and use the original state for every call. Each doubleword
reads four consecutive bytes and applies `LOGHEAD 8` to each. They
combine the bytes little-endian using shifts by 8 and 16 and logical
OR. The quadword joins the doubleword at the fixed address with the
doubleword four bytes higher, shifted by 32. The source returns a
single value, with no new state. The executable address guard supplies
no hypotheses in these logical equations.

These equations supply the value at the first PML4 read binder.
Permission checks, later walk stages, and the six external step
bindings remain open.

The native exporter evaluates the translated bodies using the certified
abstract readers on small persistent record objects. Cases cover
distinct byte lanes, shifted windows, application view, signed and
out-of-range addresses, off-guard addresses, and malformed states.
Reproduce with pinned ACL2 8.7 SBCL and certificates built with
`X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_rm_low_64.py --checkout "$ACL2_CHECKOUT" --emit /tmp/rm-low-64.json
cmp /tmp/rm-low-64.json corpus/acl2/x86-rm-low-64/acl2-8.7.json
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Tests'
```
