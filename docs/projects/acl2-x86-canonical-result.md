# Logical x86 64-bit canonical address result

Lean checks the final one-argument lambda in the certified
`X86ISA::EA-TO-LA$INLINE/5` 64-bit branch. Its input is the candidate
linear address. The lambda applies the pinned
`X86ISA::CANONICAL-ADDRESS-P$INLINE/1` and returns a two-element ACL2 list.
It returns `(NIL address)` for a signed 48-bit integer and
`((:NON-CANONICAL-ADDRESS address) 0)` otherwise. Both equations hold
for every standard ACL2 object. In particular the error retains the
original object. [Pinned source][source] · [Lean equations][proof]

The proof reuses the canonical-address definition and signed interval
theorem from `ADD-TO-*IP`. The native checker compares the entire
`EA-TO-LA` body with the pinned [compatibility fixture][compatibility],
then extracts the 64-bit lambda with its original binding. Its other
native declaration matches the canonical predicate already checked in
Lean. There is one stored copy of the parent translated body.
[Fixture][fixture]

| Remaining composition in `RME08$INLINE/5` | Dependency |
| --- | --- |
| Select the address branch | Mode dispatch, the 64-bit FS/GS selector and the compatibility null-selector test |
| Compute the candidate | Segment base and bounds, plus `I64(BASE + N64(EFF-ADDR))` for 64-bit FS/GS |
| Authorize the read | The code-segment read permission check in `RME08$INLINE/5` |
| Read the byte | The logical `RML08/3` equation and state result |

The compatibility interval and this canonical-result check cover two
pure continuations. The six external bindings and the step, run and
halted theorem domains remain unchanged.
[RME generating event][rme] · [Step frontier][frontier]

## Reproduce

Use the certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
Native observations evaluate only the selected one-argument lambda.
They include both sides of the signed boundary, signed 64-bit endpoints,
nonintegral numbers and nonnumeric objects.
[Certification instructions](acl2-x86isa.md#reproduce)

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_canonical_result.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_canonical_result.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-canonical-result/acl2-8.7.json
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
```

[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/segmentation.lisp#L380-L395
[proof]: ../../Silmaril/Logic/ACL2/X86Run/WithStep/CanonicalResult/Thms.lean
[compatibility]: ../../corpus/acl2/x86-segment-interval/acl2-8.7.json
[fixture]: ../../corpus/acl2/x86-canonical-result/acl2-8.7.json
[rme]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/top-level-memory.lisp#L184-L207
[frontier]: ../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
