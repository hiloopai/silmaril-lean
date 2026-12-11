# Logical x86 64-bit address candidate

Lean checks the candidate passed to the final lambda of the certified
`X86ISA::EA-TO-LA$INLINE/5` 64-bit branch. The source projection replaces
the one call to `SEGMENT-BASE-AND-BOUNDS$INLINE/3` at mode zero with a
supplied ACL2 object. It preserves the translated FS/GS discriminator,
lambda binders, three `MV-NTH` selections, and the `HIDE` calls on the
ignored bounds. The continuation equation holds for every standard ACL2
object supplied as the effective address, selector, or bounds result.
[Pinned source][source] · [Lean equations][proof]

For selector 4 or 5 the candidate is `I64(BASE + N64(EFF-ADDR))`.
`BASE` is slot zero of the bounds result. The wrapper equations reuse
the checked total `LOGHEAD` and `LOGEXT` operations. Every other selector
passes the original effective-address object through. The proof covers
nonintegral inputs and malformed bounds with the same ACL2 operations.

The separate mode-zero bounds equation uses the actual `MSRI/2`
reader. Selectors 4 and 5 read indices 1 and 2 respectively, and
other selectors return base zero. Lower and upper bounds are zero.
Both public and abstract reader bodies match the earlier pinned mode
fixture. The composition theorem substitutes this checked result into
the candidate projection for every state object.
[Bounds source][bounds] · [Mode fixture][mode]

| Remaining equation | Source boundary |
| --- | --- |
| Full 64-bit branch | Insert the checked candidate at the original call site and compose the canonical check and result lambda under the mode-zero discriminator. |
| Full `EA-TO-LA$INLINE/5` | Check the compatibility null-selector test and compatibility `SEGMENT-BASE-AND-BOUNDS$INLINE/3` result, join them to the checked interval continuation, and cover the fallback mode result. |
| Full `RME08$INLINE/5` | Compose code-segment read permission, complete address translation, and the `RML08/3` flag, byte and state transition. |

All six external step bindings remain. The step, run and halted equations
retain their existing domains. [Step frontier][frontier] · [RME event][rme]

## Reproduce

Use certified ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The opt-in export checks the full parent and native wrapper identities
and evaluates only the candidate projection and the selected logical
bounds branch. The sparse samples cover both MSRs, signed wrap, missing
fields, bad tails and malformed objects.
[Certification instructions](acl2-x86isa.md#reproduce) · [Fixture][fixture]

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_long_mode_candidate.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_long_mode_candidate.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-long-mode-candidate/acl2-8.7.json
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
```

[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/segmentation.lisp#L380-L395
[bounds]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/segmentation.lisp#L153-L163
[rme]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/top-level-memory.lisp#L184-L207
[proof]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/LongModeCandidate/Thms.lean
[fixture]: ../../../corpus/acl2/x86-long-mode-candidate/acl2-8.7.json
[mode]: ../../../corpus/acl2/x86-operation-mode/acl2-8.7.json
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
