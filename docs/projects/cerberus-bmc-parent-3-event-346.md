# Cerberus parent 3: Event-5 exclusion at node 346

The same scoped wire that accepts 311 and all three reflection leaves now
accepts native `346 ← [347]` and `347 ← [348,349,479]`. Row 348 reflects
`is-#E_5` on ref 1022 to the equality with constructor ref 655. Row 349
proves the disequality by ordered resolution from `[350,352]`; row 479
assumes the positive tester. Row 347 is false/ref 114 under exactly
`(479,7607)`. Row 346/ref 7608 discharges only that local and retains all
of 349's computed support, with no tracker or other locals.

| Computed support (ordered slots) | 919 | 588 | 396 | 1042 | 1258 | 292 | 399 | 402 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Asserted proof ordinal | 447 | 432 | 34 | 401 | 384 | 378 | 358 | 66 |
| Conclusion ref | 4939 | 2310 | 1317 | 6073 | 7340 | 890 | 1320 | 1327 |

These are the checked dependencies, not a claim of semantic minimality.
The 346 cone contains 140 distinct native nodes. The wider 54 cone (259
nodes) still fails closed in the exporter: it includes PNVI datatype
projection and arithmetic theory steps not added here. See the
[Event-0 frontier](cerberus-bmc-parent-3-event-54-frontier.md) for the
first proof-local clock expression that blocks the 67 branch.

## Bounded Boolean rule

One new replay rule, `split-prop`, checks the same typed Boolean reification
as `propositional` but propagates constants at each restriction rather than
building a full truth table. A restriction substitutes the same value at
every syntactically identical subformula in the reification. Soundness
checks both cases of the value of that subformula under the same valuation.
Search tries first and last atoms, and, separately, an exact repeated
compound (useful for definitional axioms such as 361). Each strategy spends
at most 2,048 branch visits; the right subtree receives only the budget
left over from the left. This does not raise the old 12-atom table cap.
Rows still inherit their accepted parents' contexts and asserted support.
No new theory interpretation is added. Existing exact `mp`, `trans-two`,
and positional Boolean congruence handle matching native edges in this cone.

## Remaining premises and finite interpretation

`Event346.clause_of_remaining` supplies both 311 and 346 on this wire. It
still requires truth of their respective support, exclusion 54 under the
exact node-52 locals, and `Event52.InRange m` (`m.rfInv 2 < 6`). Neither 52
nor 53 is an accepted replay row. The unchanged sidecar attributes their
native edges but proves neither. No result is claimed for 51 or for native
query transfer.

The typed DAG declares Event (`x4576656e74`) with six ordered nullary
constructors and no fields. To justify a finite interpretation, check that
exact declaration with empty field lists, match refs
`[670,667,664,661,658,655]` to constructor indices 0–5, check the six
recognizer keys and common operand, and verify that installed node 1022
is the exact `rf_inv!155 : Event → Event` applied to ref 664 (index 2).
The RF inverse is Event-valued; it is not a constructor payload selector.

Interpret Event as `Fin 6`, with constructors by index and recognizers by
equality. A single total `ρ : Fin 6 → Fin 6` must feed equality, clocks,
guards and testers. Agreement of the replay meaning of ref 1022 with
`(ρ ⟨2, by decide⟩).val` would establish the range premise by `Fin.isLt`
and `Event52.range_iff`. At the native boundary that agreement needs a
sort-respecting encoding of the actual datatype carrier, including
exhaustion and recognizer semantics, and preservation of the exact RF
application. Typed syntax and the sidecar do not establish that agreement.
Do not truncate an arbitrary `Nat` RF interpretation modulo six.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-event-other-exclusion-v1.patch` after the
[311 overlay](cerberus-bmc-parent-3-event-311.md). Use its flags and target
list with `SILMARIL_BMC_TYPED_OR_EVENT_OTHER_EXCLUSION=346` added. The
observer requests 346 after the earlier refs, with the closed goal still
13, and does not add a solver query. Split the bundle and run
`python3 tools/cerberus-bmc/test-event-346.py PACKET` on both captures.

The 251-row bundle SHA-256 is
`4dbdc465cfbcdc8725d9a0f3b90f96c5e58fa144cecf39712181f65cc4241d12`.
The installation, DAG, asserted, proof and Event-52 sidecar sections are
unchanged from 311; flag-off reproduces the entire 311 bundle. The
controls reject reordered parents, substitutions for the local ordinal or
formula, omitted slot 919, a non-tautological rewrite, using the ordinary
truth table for 472, the open conflict as a goal, and altered attribution.
