# Cerberus parent 3: consume the co-clock clause at node 70

This cut adds the first native consumer of [row 71](cerberus-bmc-parent-3-co-clock-68.md)
on the route to 67. It checks **`70 ← [71,72,61,75,78]`** in native order
without adding a new replay rule. Ref 8014 is the ordered clause
`[8007,4780,8001]`: the negated composite, the negative `same_loc` literal,
and the exact typed co-clock comparison. It does not prove any single
one of these disjuncts by itself.

| Parent | Conclusion ref | Computed asserted support |
| --- | ---: | --- |
| 71, definitional clause | 8008 | `[]` |
| 72, `#E_1` guard from `[73,74]` | 1181 | `[395]` |
| 61, `#E_0` guard from `[62,63]` | 1190 | `[394]` |
| 75, `#E_1` EventType clause from `[76,77]` | 5759 | `[401]` |
| 78, `#E_0` EventType clause from `[79,80]` | 5764 | `[400]` |

All parents and row 70 have empty local context. `CoClock70.sound`
requires the truth of exactly the computed support `[400,401,395,394]`
(restored slots, not proof ordinals, and no tracker). It does not use
the local at 57 or discharge any assumption.

## Residual at 67

`67 ← [68,69,140]` and `69 ← [70,81,131]` are still open. Requests for
81 and 131 fail during export; a later request for 67 fails as well,
after 68, 71 and 70 have been selected on the same live wire:

* **81** (`same_loc!154(#E_0,#E_1)`) needs `[82,89]`. The 82 branch
  includes premise-free def-axiom 83 with proof-local comparisons of
  PNVI index differences; the 89 branch reaches arithmetic 94 and
  `triangle-eq` 96. The co-clock term profile does not admit those PNVI
  selector/arithmetic expressions.
* **131** needs `[132,133,136]` to establish `¬8001`. The arithmetic
  leaves are 132 (unannotated `arith`) and 137 (`triangle-eq`); 133 uses
  the exact `>`/negated-`≤` rewrite 135. The original assertions at
  134/slot 377 and 139/slot 376 are on this branch, not inputs to 70.
* **140** was serialized in the baseline diagnostic, where its Lean
  row check first failed at premise-free rewrite **146/ref 8018**. The
  [140 cut](cerberus-bmc-parent-3-co-clock-140.md) adds the typed bridge
  below and closes that branch without closing 67. It replaces installed
  strict comparison 5808 (`co_clk!153(#E_0) < co_clk!153(#E_1)`, children
  `[1195,1186]`) in assertion 145/ref 5811 with `¬8001`, inside the
  modification-order equation. The current checker has no typed bridge
  between the strict installed comparison and that negated normalized
  difference. It must not identify them as Boolean atoms. In this probe
  146 and five dependent rows were rejected; 140 was not checked. The
  prospective bridge is ordered integer equivalence under the same
  `coClock` interpretation, not extra truth of slot 1002 or a replacement
  for the native rewrite.

Row 295 is on the independent **162** branch, not in this residual at
67. This cut establishes neither 54 nor finite Event range nor native
input transfer. The sidecar supplies no accepted 52 or 53.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-co-clock-70-v1.patch` after the co-clock
68/71 overlay. Add `SILMARIL_BMC_TYPED_OR_CO_CLOCK_70=1` to that run; the
observer selects 70 after 68/71 and leaves goal 13 unchanged. Then run
`python3 tools/cerberus-bmc/test-co-clock-70.py PACKET` on the split bundle
with its Event-52 sidecar. The 265-row bundle SHA-256 is
`8cb4600c2d53b236669166e58b9378e9ee1ae139d658c3baf08c52c96eaba90e`.
Flag-off reproduces the 68/71 bundle. The original DAG, asserted,
installation, proof and attribution sections match that capture. The
controls reject parent and disjunct reordering, omission of an EventType
parent or guard input, substitution of the strict comparison, and
selection of the independent tester local as a closed goal.
