# Logical no-TLB walk boundary

The native exporter checks the certified ACL2 8.7 logical
`IA32E-LA-TO-PA-WITHOUT-TLB` wrapper and its call to
`IA32E-LA-TO-PA-WITHOUT-TLB-INTERNAL`. The public wrapper derives the
controls and passes them in the checked ten-formal order. The Lean
equation checks the complete translated internal body. It keeps
the objects supplied by the public wrapper as explicit inputs.

The internal wrapper tests APP-VIEW and returns `(T 0 state)` in
application view. In system view it applies the signed 48-bit address
and access-kind fixes. It reads control register 3, selects bits
51:12 after the 64-bit CR3 fix, and shifts that result left by 12
for the PML4 table base. The certified call passes the base and the
other ten objects in their original order. The walk result is
projected using total MV-NTH. A non-NIL flag returns
`(T 0 walked-state)`, and a NIL flag preserves the returned address
and state.

The interpretation takes MEMBER-EQUAL, CTRI, and the PML4 walk as
explicit functions at their certified arities. The address fix, field
projection, APP-VIEW, ASH, and MV-NTH reuse existing Object semantics.
The native observations substitute a CTRI value and a PML4 result
that records its arguments. They exercise both views, normalized
and malformed inputs, CR3 boundaries, and both return branches.
The public input assembly and lower-level walk remain open.
The checked step frontier stays at six external bindings.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Tests'
```

Reproduce the fixture with pinned ACL2 8.7 SBCL and certificates
built with `X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_no_tlb_walk_boundary.py --checkout "$ACL2_CHECKOUT" --emit /tmp/no-tlb-walk-boundary.json
cmp /tmp/no-tlb-walk-boundary.json corpus/acl2/x86-no-tlb-walk-boundary/acl2-8.7.json
```
