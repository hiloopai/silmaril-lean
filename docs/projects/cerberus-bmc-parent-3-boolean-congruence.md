# Cerberus parent 3: positional Boolean congruence

The scoped `bool-congr` rule compares the ordered argument lists of two
applications of the same typed Boolean `and` or `or`. A `skip` requires
identical packet refs. Every other position names an earlier accepted
Boolean equality whose two child refs exactly match that position, in
order. The alignment consumes both lists completely. Accepted reflexive
parents are retained if supplied; their context and support are not elided.
The soundness proof folds `and_congr` and `or_congr` over the alignment, in
one replay interpretation. It uses no truth table for the enclosing row;
the existing twelve-atom cap is unchanged.

The opt-in observer emits the rule from native `monotonicity` only, using
live operand identity and consuming the actual ordered native proof
parents. The pinned regression checks these four native `or` rows with
all of their parents checked earlier in the same 125-row wire:

| Row/ref | Child refs | Positions | Ordered native parents | Truth-table atoms |
| --- | --- | ---: | --- | ---: |
| 222 / 7632 | 7630,7631 | 8 | 223–228 | 24 |
| 268 / 7705 | 7703,7704 | 15 | 269–281 | 26 |
| 411 / 7732 | 7730,7731 | 8 | 412–417 | 24 |
| 457 / 7804 | 7802,7803 | 15 | 458–470 | 26 |

The parents are premise-free rewrites checked by the existing cap per
parent. All four new rows have empty local context and asserted support.
Rows 13, 37 and 46 still replay on that wire, but no inference joins these
results to them. Native transitivity rows 221, 267, 410 and 456 consume the
four new rows respectively and remain open. The separate requests for
monotonicities 148, 930, 945 and 964 fail closed in the observer; their
proof terms include normalized integer clock comparisons that this batch
does not import. These are not additional checked rows.

## Exact next dependencies for 51 (native attribution only)

All six Event tester operands are the same application `rf_inv!155(#E_2)`
at installed ref **1022**, with `#E_2` argument ref **664**. The following
are installed constructor and left-to-right equality refs in this packet;
the six tester occurrences themselves are proof-local (the prior node-46
cut imports tester ordinal 3, not all six).

| Event / ordinal | Constructor ref | Equality `1022 = constructor` ref | Role in 51 |
| --- | ---: | ---: | --- |
| `#E_0` / 0 | 670 | 1937 | Excluded by native 54 |
| `#E_1` / 1 | 667 | 1895 | Alternative at 52; excluded by 480 |
| `#E_2` / 2 | 664 | 1853 | Excluded by native 311 |
| `#E_3` / 3 | 661 | 1811 | Surviving tester at 51 |
| `#E_4` / 4 | 658 | 1769 | Alternative at 52; excluded by 899 |
| `#E_5` / 5 | 655 | 1716 | Excluded by native 346 |

* **`52 ← [53]`:** the exact ordered clause is `[T₁,T₃,T₄]`. The
  datatype conflict at 53 consumes `[54,310,311,344,345,346]`, the negated
  testers in ordinal order 0–5. The local negative tests at 310/344/345
  must be discharged by identity, not by a count. The other negatives come
  from `54 ← [55]`, `311 ← [312]`, and `346 ← [347]`; at 55, 312 and 347
  the tester-to-equality leaves 56, 313 and 348 use the same schema as 48.
  A reusable coverage rule will need a six-constructor law for this exact
  Event carrier/operand; the current `Nat` interpretation alone supplies
  no such law. Also needed: exact ordered conflict and discharge, with
  external locals/inputs retained.
* **`480 ← [481,486]`:** 481's conflict `482 ← [483,484,485]` uses
  left-to-right tester reflection at 483. The other parent
  `486 ← [487,895]` excludes `1022 = #E_1`. Its branch includes the exact
  installed Boolean equation at slot 135/ref 433 (assertion 898), with
  operands `[298,432]`; ref 432 is the `ite` with children `[417,430,431]`
  and test 417 on `Loaded_Int` ref 416. Native row 895 also takes local
  `(41,359)`. Reusable typed
  `ite` and ordered clause checking are needed; the guard cannot be assumed.
* **`899 ← [900,905]`:** `901 ← [902,903,904]` uses reflection at 902 in
  the **reverse equality orientation**, `#E_4 = 1022`. The other parent
  `905 ← [906,911]` also uses that orientation after the explicit symmetry
  branch `906 ← [907]`, `907 ← [908,909]`, `909 ← [910]` and the exclusion
  at `911 ← [912,914]`. Do not alias the reverse equality to ref 1769 by
  commutative matching. This branch includes the exact EventType load/RMW
  alternatives (refs 1023/1024/1026/1028) and typed `sb_rf!184` comparisons.

Once all three inputs are accepted, `51 ← [52,480,899]` must perform exact
ordered unit resolution. Then `45 ← [46,51]` resolves the checked clause at
46 to equality ref 1811. Node 44 lifts this equality through the same
`guard!162 : Event → Bool` head at refs 1090/1172 (arguments 1022/661).
Reuse typed unary congruence there, Boolean equality symmetry at 43 and
`not` congruence at 42, then exact MP `36 ← [37,42]`, carrying both
parents' computed locals and sources. None of these six edges is checked
here. Neither parent 16, the step at 12, nor native input transfer follows
from the diagnostic inventories.

## Reproduce

Use the node-46 overlay chain with
`tools/cerberus-bmc/typed-or-bool-congr-v1.patch` last. Set its flags plus
`SILMARIL_BMC_TYPED_OR_BOOL_CONGR=1` and use target
`698,13,37,46,222,268,411,457,13`. Split the result and run
`python3 tools/cerberus-bmc/test-boolean-congr.py PACKET`. Bundle SHA-256:
`1069c715a6f81c6aaf15b9898fc522447860bea058fa38b0b19fdec635c9ad80`.
The two captures match each other; the original DAG, proof, assertions
and installation are unchanged. Unsetting the new flag and restoring the
node-46 target yields the prior bundle. There is no extra solver query.
