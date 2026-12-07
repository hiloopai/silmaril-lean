# Checked PNVI parent 1281 of the final Cerberus proof

The original later tracked query and its installed DAG, tracker and asserted
section are unchanged. After the overlay chain through
`typed-or-accessor-replay-v1.patch` apply
`tools/cerberus-bmc/typed-or-pnvi-replay-v1.patch`. Capture the pinned
`read_g` as in [accessor replay](cerberus-bmc-accessor-replay.md), with
`SILMARIL_BMC_TYPED_OR_PNVI_CUT=1`, `SILMARIL_BMC_TYPED_OR_REPLAY_TABLE=1`,
`SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=1281`, and the accessor cut unset.
Use the v4 splitter and then run
`python3 tools/cerberus-bmc/test-parent-1281.py PATH_TO_SPLIT_PACKET`.
The observer uses the live declaration from the installed allocated pointer
binding to identify the proof-only nullary constructor of the same sort;
Lean checks both PNVI datatype schemas before admitting the null role.

## Exact checked slice

- Asserted nodes 1197 and 1199 join to **slot 172/ref 633** (`631 = 632`,
  where 632 is the allocated constructor) and **slot 173/ref 634**
  (`294 = 631`). Both use the same packet-local pointer 631.
- Hypothesis 1285/ref 7582 introduces only the local equality
  `null_pnvi = 294`. Symmetries 1196, 1198 and 1284 lead to 1283/ref 7584,
  using exactly those three accepted, ordered parents. The result is
  allocated constructor 0 on the left, null constructor 1 on the right.
- 1282 checks their disjointness under the shared typed denotation. It still
  has local context `[(1285,7582)]` and both installed sources. The native
  datatype annotation is not the justification for the rule.
- 1281/ref 7585 concludes `¬ (null_pnvi = 294)` by discharging exactly that
  singleton local equality, retaining computed asserted support **172, 173**.
  The open conflict at 1282 is not selectable as a closed result.

`Parent1281.typed_sound` exposes the conclusion from the two exact original
bindings under one `Replay.Model`. `pnviDenote` uses the typed `Body1.Pointer`
constructors for allocated/null/function (allocated provenance uses the
same integer denotation, and the address its index denotation); data inputs
are not interpreted as arbitrary Boolean equality bits. Where the bounds
projection is used, its named PNVI pointer constants use the same model
field for both bound operands and pointer equality.

The theorem ranges over this shared typed interpretation and assumes the
truth of the two original bindings in it. Transfer from a native later
query model still needs agreement on exact constants 294 and 631 and the
address at ref 625, standard integer provenance, and coherent PNVI
constructor/address interpretations in that **same** model. In particular
the earlier five-site bounds realization alone does not supply ref 294 or
the installed address constant. No activation bit, slot 1315, or array read
is a premise for this closed parent. There is no claim about models of the
rest of the query. The native observer remains the attribution boundary.

This is one immediate parent of native false root 0, not a checked false
root. The other branches, including parent 2, remain separate work. The
55-leaf native inventory is diagnostic, not computed Lean support for root 0.

Controls reject either missing binding, a reordered chain, a non-constructor
on the null side, a changed discharged operand, selection of the open
conflict, and a swapped constructor ordinal in the schema.
