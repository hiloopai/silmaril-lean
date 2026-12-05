# ACL2 8.7 logical segment bounds

The fixture uses ACL2 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`
with `X86ISA_EXEC=nil`. The full `SEGMENT-BASE-AND-BOUNDS$INLINE/3`
translation comes from `machine/segmentation.lisp`. The generated
`SEG-HIDDEN-BASEI/2` and `SEG-HIDDEN-BASEI$A/2` come from the state
declaration in `machine/state.lisp`. The data-descriptor projections
and their fix come from `utils/segmentation-structures.lisp`. The
checker verifies each exported signature and translated body hash
against the pinned step-closure manifest.

The Lean equations quantify over all standard ACL2 objects. The
compatibility branch uses the total persistent XR readers and ACL2
numeric comparisons. It truncates the base to 32 bits and uses the
translated 16-bit descriptor fix before projecting E and D/B. CS fixes
E to zero. With E set, the lower bound is one plus the limit and the
upper bound is determined by D/B. The full bounds equation also checks
the mode-zero MSRI branch and the zero triple for other modes.

The compatibility continuation binds the complete bounds result at the
original call site and uses the translated `MV-NTH` slots. Its source
projection starts after the mode and null-selector tests.
`addressWithFinalizer_equation` then supplies this result and the
checked mode-zero candidate to the pinned dispatch. Its one supplied
function represents the translated unary canonical-result lambda.
A whole-body `EA-TO-LA$INLINE/5` equation still requires inserting
that lambda's checked equation at the original binder. The code-segment
permission check and `RML08/3`'s logical `RB/4` call remain
obligations for `RME08$INLINE/5`.

Run the source and mutation checks, strict scoped Lean build and axiom
audit with

```sh
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Tests'
```

For independent native reproduction, use the pinned SBCL ACL2 checkout
with the certified `machine/x86` and `machine/segmentation` books.

```sh
python3 -I tools/acl2-x86isa/check_compatibility_bounds.py \
  --checkout /path/to/acl2-8.7 --emit /tmp/compatibility-bounds.json
cmp /tmp/compatibility-bounds.json corpus/acl2/x86-compatibility-bounds/acl2-8.7.json
```

The native observations evaluate the logical translations on sparse
ACL2 objects, including bad tails, malformed inputs, and descriptor
and interval boundaries.
