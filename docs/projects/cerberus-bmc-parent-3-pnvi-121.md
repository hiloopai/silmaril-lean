# Cerberus parent 3: the triangle leaves of 118 and 120

This cut extends the [native 117 cut](cerberus-bmc-parent-3-pnvi-117.md).
Both new leaves have empty parents, locals, and asserted support.

| Row | Ref | Ordered clause |
| --- | --- | --- |
| 119 | 8109 | `¬(x = p) ∨ x-p ≤ 0` |
| 121 | 8112 | `¬(u = 3+p) ∨ u+(-1)*(3+p) ≥ 0` |

Here `x`, `p`, and `u` are the shared PNVI indexes at refs 1478, 8081, and
1490. Row 119 reuses the checked `≤` triangle rule. Row 121 checks the
same ordered offset shape as row 117, including literals 3, −1 and 0;
its positive comparison and negated equality use the same integers.

The remaining obligations are ordered as follows:

- `118 ← [119,110]`; 110 must establish `x = p` and still depends on the
  unsupported zero-parent substitution 115. This cut does not attach a
  premise to 115.
- `120 ← [121,122]`; 122 must establish `u = 3+p` via `[123,129]`.
  On the first branch `123 ← [124]`, `124 ← [125,128]`, and
  `125 ← [126,127]`. Row 126 is the original slot 412 assertion; it is
  not evidence that the zero-parent substitutions 127 and 128 are
  sound. The other branch is `129 ← [130]`, with 130 the exact datatype
  identity `3+p = index(addr(3+p))`. These branches are not checked here.
- `116 ← [117,118,120]` is not accepted; no native input transfer is claimed.

Apply `tools/cerberus-bmc/typed-or-pnvi-121-v1.patch` after the 117 overlay
and also enable `SILMARIL_BMC_TYPED_OR_PNVI_121=1`. Use
`tools/cerberus-bmc/CheckPnvi121.lean` with DAG, asserted, table, and
attribution files. The 309-row bundle SHA-256 is
`c1fab0ad3bd149d3fd6d8dfc597901de30a8e1d29f8fe53af9310955301e339e`.
