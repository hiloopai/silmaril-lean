# Cerberus parent 3: native sign clause 132

The first unsupported theory node on the 131 branch after adding export
of `co_clk!153(Event) ≤ 0` was **132** (`th-lemma`, bare `[arith]`, no
parents). This cut accepts only the following ordered typed clause:

```
a ≤ 0 ∨ ¬(b ≤ 0) ∨ ¬(a + (-1) * b ≤ 0)
```

At this native node `a` is `co_clk!153(#E_1)` (1186) and `b` is
`co_clk!153(#E_0)` (1195). Ref **8043** is `or [8040,8042,8015]`:
8040 is `le [1186,17]`, 8042 is `not [8041]` where 8041 is
`le [1195,17]`, and 8015 is the negation of the existing difference
comparison 8001. Ref 17 is literal Int zero and ref 272 is literal Int
minus one. `co_clk!153` has exact profile `Event → Int`, not the
separate `sb_rf!184` declaration of the same profile.

The exporter checks the native zero-parent inference, its annotation,
and the ordered term shape using live AST equality. It anchors the
clock declaration in the live installed slot 377 and does not consume
that slot's truth for 132. The rule `co-clock-sign` does not trust
`[arith]`: the Lean checker checks the exact ordered typed conclusion,
and the proof interprets all three literals in one model. If the first
two are false, then `a > 0` and `b ≤ 0`, so `a - b > 0` and the third
is true. No atom valuation, asserted input, or local assumption is
needed. `CoClock132.sound` gives this unconditional clause once the
packet and exact site have checked.

The existing frontier is unchanged: 134 (ref 1284) keeps `[slot 377]`,
and 139 (1283) and its exact symmetry 138 (7573) keep `[slot 376]`, all
with empty contexts. This does not transfer truth of either installed
slot to the shared model. The distinct `triangle-eq` row 137, the
135/133 rewrite and MP, and join 131 are not checked by this cut; see
[the separate 131 cut](cerberus-bmc-parent-3-co-clock-131.md). Neither
cut checks 69, 67 or 54, or the independent 162/295 branch.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-co-clock-132-v1.patch` after the
[140 overlay](cerberus-bmc-parent-3-co-clock-140.md). With the same
invocation enable `SILMARIL_BMC_TYPED_OR_CO_CLOCK_132=1`; the selected
closed goal remains 13. Run `python3 tools/cerberus-bmc/test-co-clock-132.py
PACKET` on the split capture including its attribution sidecar. The
287-row bundle SHA-256 is
`1ba7f9c03279e4cbdabe65693c5d6de89019c48fb813b79d49800a068893d199`.
The DAG, native proof, asserted mapping, installation and sidecar
match the 140 capture; flag-off reproduces its full bundle. The
mutations exercise exact negation, operand orientation, literals,
operator, and the wrong installed clock symbol.
