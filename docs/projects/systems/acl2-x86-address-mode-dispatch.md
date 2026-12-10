# Logical x86 effective-address mode and selector dispatch

Lean checks the outer mode and selector branches of the pinned
`X86ISA::EA-TO-LA$INLINE/5` definition. The projection supplies an arbitrary
ACL2 object at the 64-bit result site and at the compatibility continuation
site. It keeps the native tests, null-selector error, and unsupported-mode
result. The equation quantifies over every standard ACL2 object for the
mode, segment, state and both supplied results.
[Pinned source][source] · [Lean equations][proof]

Mode zero selects the 64-bit result. Mode one checks the visible selector
unless the segment argument is CS or SS. A value below four produces
`((:NULL-SEGMENT-SELECTOR segment) 0)`, and otherwise the supplied compatibility
result is returned. Other mode objects yield
`((:UNIMPLEMENTED-PROC-MODE mode) 0)` and retain the original mode object.

The selector test uses the checked `SEG-VISIBLEI/2` reader and its
`SEG-VISIBLEI$A/2` body, through the total logical `XR/3` record model.
The supplied result positions are the ones immediately after the mode and
selector decisions. The full address theorem still needs those positions
filled by their checked continuations, including the compatibility
segment-bounds branch. The byte read separately needs its permission check
and `RML08/3`. All six step bindings remain unchanged.
[Compatibility interval](acl2-x86-segment-interval.md) · [Step frontier][frontier]

## Reproduce

Use certified ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The checker matches the complete parent from #7288's stored fixture and
pins both reader bodies and numeric equality. It evaluates the projected
dispatch and only the logical reader on sparse objects. Cases cover the
three-to-four threshold, CS and SS exemptions, malformed and missing
records, off-guard modes, and NIL continuation results.
[Certification instructions](acl2-x86isa.md#reproduce) · [Native fixture][fixture]

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_address_mode_dispatch.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_address_mode_dispatch.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-address-mode-dispatch/acl2-8.7.json
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
```

[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/segmentation.lisp#L380-L422
[proof]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/AddressModeDispatch/Thms.lean
[fixture]: ../../../corpus/acl2/x86-address-mode-dispatch/acl2-8.7.json
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
