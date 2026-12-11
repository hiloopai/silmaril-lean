# Logical x86 compatibility-mode segment interval

The pinned translated `EA-TO-LA$INLINE/5` calls
`SEGMENT-BASE-AND-BOUNDS$INLINE/3` after taking the compatibility-mode
branch and passing the null-selector test. Lean checks the exact lambda
that consumes the returned multiple values. The lowering preserves all its
formals and actuals, including the translated type-annotation binders and
`MV-NTH` slots 0, 1 and 2. The equation quantifies over arbitrary standard
ACL2 objects for the bounds result, effective address, segment and size.
[Pinned source][source] · [Lean equations][proof]

The bounds result supplies the base, lower bound and upper bound. The
continuation tests the effective address against the lower bound and the
last byte against the upper bound. The last byte uses the nested source
addition `address + (size + -1)`. A passing interval returns ACL2 NIL and
the sum of the base and effective address narrowed modulo `2^32`.
A failing interval returns the original `:SEGMENT-LIMIT-FAIL` descriptor
and zero. The equation uses total ACL2 arithmetic, comparisons and list
selection, including for fractional values, symbols, and dotted bounds.

This increment supplies the arithmetic continuation only. Composing it
into the full address translation still requires the mode and selector
branches, `SEGMENT-BASE-AND-BOUNDS$INLINE/3`, and the 64-bit path. The
pinned `RME08$INLINE/5` also checks code-segment read permission and calls
`RML08/3`. All six step bindings remain external.
[RME generating event][rme] · [Checked frontier][frontier]

## Reproduce

Use the certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The checker compares the two exported signatures and their translated
body hashes against the pinned closure. The native observations
evaluate only the selected arithmetic lambda. Cases include both
inclusive endpoints, wrap and non-wrap outcomes, malformed bounds,
a fractional address and a zero or nonnumeric size.
[Certification instructions](acl2-x86isa.md#reproduce) · [Fixture][fixture]

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_segment_interval.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_segment_interval.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-segment-interval/acl2-8.7.json
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/segmentation.lisp#L380-L427
[rme]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/top-level-memory.lisp#L184-L207
[proof]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/SegmentInterval/Thms.lean
[fixture]: ../../../corpus/acl2/x86-segment-interval/acl2-8.7.json
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
