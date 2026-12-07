# Cerberus parent 3: conditional reconstruction through 116

This supplement is separate from the [native offset identity cut](cerberus-bmc-parent-3-pnvi-130.md).
`Pnvi116Supplement.attach` links the checked prefix to the full diagnostic by
exact term definitions, prefix rows, ordered suffix and typed conclusions.
It checks that none of the supplemental rows are in the accepted table.
The full diagnostic does not pass `Scoped.validate`.

The attachment checks original slot 172/ref 633 (`631 = 632`) and slot
173/ref 634 (`294 = 631`) against the typed packet. Their truth is required
via `InputsOn`, never inferred from their installation. The supplement's
shared interpretation gives the exact installed term `index(get_addr(632)) + 3`
its arithmetic meaning, retaining its operand order in the AST. This is
needed at 126 and 127; the other offset terms use the already checked
`3 + index(...)` denotation. Neither change nor premise is installed as a
native replay rule.

| Row / ref | Exact ordered parents or separate premise | Conditional support (slot numbers) |
| --- | --- | --- |
| 126 / 1354 | checked original assertion | `[412]` |
| 127 / 8120 | no native parents; separately attach ref 633 | `[172]` |
| 128 / 8122 | no native parents; separately attach ref 634 | `[173]` |
| 125 / 8119 | `[126,127]` | `[412,172]` |
| 124 / 8121 | `[125,128]` | `[412,172,173]` |
| 123 / 8123 | `[124]`, index congruence | `[412,172,173]` |
| 122 / 8110 | `[123,129]`, with checked 129 | `[412,172,173]` |
| 114 / 1339 | checked original assertion | `[407]` |
| 115 / 8125 | no native parents; separately attach ref 634 | `[173]` |
| 113 / 8124 | `[114,115]` | `[407,173]` |
| 112 / 8126 | `[113,105]`, with checked 105 | `[407,173]` |
| 111 / 8127 | `[112]`, index congruence | `[407,173]` |
| 110 / 8098 | `[111,106]`, with checked 106 | `[407,173]` |
| 118 / 8101 | `[119,110]` | `[407,173]` |
| 120 / 8106 | `[121,122]` | `[412,172,173]` |
| 116 / 8062 | `[117,118,120]` | `[407,173,412,172]` |

Row 122 proves `u = 3+p`, resolving the negative equality in 121 to yield
120 (`u + (-1)*(3+p) ≥ 0`). It does not feed 118: 118 resolves the negative
`x = p` literal in 119 via row 110. That branch first needs unsupported
row 115 and the separate ref 634 premise. The Lean countermodel makes both
114 and 126 true while 115, 127, and 128 are false. All three rows reject
independently when appended to the checked prefix. No local hypotheses
are introduced. This cut makes no claim about native input transfer or
the joins above 116.

## Diagnostic capture

In a scratch checkout only, apply
`tools/cerberus-bmc/typed-or-pnvi-116-diagnostic-v1.patch` after the pinned
130 overlay and enable `SILMARIL_BMC_PROBE_PNVI_SUBST=1` in addition to
its existing flags. This exports exact diagnostic syntax and wiring,
not a new proof rule or native receipt. The two diagnostic bundle
captures have SHA-256
`8c7343eced27446271784d7c462f2e7bf0edb5bd7d1013e117d4f02e9bdbbc83`.
Run `python3 tools/cerberus-bmc/test-pnvi-116-supplement.py PACKET` on a
split capture to check the prefix, attachment, countermodel, independent
native rejections, and suffix mutations.
