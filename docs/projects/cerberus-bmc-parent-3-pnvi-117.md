# Cerberus parent 3: PNVI order leaves 109 and 117

This extends the [native 94 cut](cerberus-bmc-parent-3-pnvi-94.md),
independently of any conditional reconstruction. Both added rows
have no native parents, no local assumptions and no asserted support.

- **109 / 8100** has ordered disjuncts `[8099,8084]`: the negation of
  `index(E1) = index(get_addr(294))` followed by the existing ordered
  `index(E1) - index(get_addr(294)) ≥ 0`. The equality and the ordered
  difference use the very same two PNVI integer values (1478, 8081).
- **117 / 8108** has ordered disjuncts `[8102,8107,8062]`, i.e.
  `¬(x-p ≤ 0) ∨ ¬(u + (-1)*(3+p) ≥ 0) ∨ x-u ≤ 0`. Here
  `x`, `p`, and `u` are refs `1478`, `8081`, and `1490`, respectively.
  In the shared integer model the first two bounds, when true, imply
  `x ≤ p` and `3+p ≤ u`, hence `x ≤ u`.

The second bound is checked in the native ordered syntax: at 8103 the
left child is literal **3** (145), not a commuted sum; 8104 multiplies
by **-1** (272) on the left, 8105 adds `u` on the left, and 8106 compares
with literal **0** (17). `u` is the installed index of
`addr_max!158(#E_0)`; `p` retains the exact pointer and selector anchors
from 94. The checker does not accept arbitrary affine forms or a proof
merely carrying the `[arith]` annotation.

A diagnostic request for `108 ← [109,110]` now exports but first fails
Lean at **115/ref 8110**, the zero-parent substitution in 113. A prefix
ending just before 115 checks. This cut does not supply a premise for
115. Requesting **116** still fails closed in the exporter: its other
parents through 118 and 120 are not checked. No joins at 89 or 81 are
claimed, nor any native input transfer. The native rejection and exact
countermodel for 103/104 are unchanged.

## Checks

Apply `tools/cerberus-bmc/typed-or-pnvi-117-v1.patch` after the 94 cut's
overlay, and enable `SILMARIL_BMC_TYPED_OR_PNVI_117=1` in the same
invocation with goal 13. Run `python3 tools/cerberus-bmc/test-pnvi-117.py
PACKET` on the split capture. The 307-row bundle SHA-256 is
`d0b7ed53b1cccec451ed98ff8504efcd454f54fb7e4dfa1262b397d3ccf79ba7`.
The proof, asserted mapping, typed DAG, installation and attribution
are unchanged from 94, and flag-off reproduces its bundle. For the
separate diagnostics, append `select 108` or `select 116` only in the
scratch exporter.
