# Cerberus parent 3: the offset constructor identity

This cut extends the [119/121 cut](cerberus-bmc-parent-3-pnvi-121.md).
It checks **130/ref 8115** without parents, and **129/ref 8116** with
exactly `[130]` (symmetry). Both have empty local contexts and support.

The integer operand is ref 8103, `3 + index(get_addr(294))` in that order.
The address constructor at ref 8113 uses installed head 1358; the
selector at ref 8114 uses installed head 1356. Row 130 uses the existing
datatype rule for `i = index(addr(i))`. In the shared replay model,
constructing and selecting the address leaves the same integer denotation.
No asserted equality or truth of an installed slot is used.

Apply `tools/cerberus-bmc/typed-or-pnvi-130-v1.patch` after the 121 overlay
and also set `SILMARIL_BMC_TYPED_OR_PNVI_130=1`. Run
`python3 tools/cerberus-bmc/test-pnvi-130.py PACKET`. The 311-row bundle
SHA-256 is `1609db0b9de05e77c4a7c304863fdea2672471fa16380924f5adcf696e8942df`.
The test distinguishes failure of exact anchor checks from failure of
replay itself.

Only the 129 branch of `122 ← [123,129]` is closed here. Its other
branch still uses unsupported substitutions 127 and 128. No conditional
support is attached in this cut. Rows 118, 120 and 116 remain open;
no native input transfer is claimed.
