# Scoped Loaded_Int coverage at native node 1271

The pinned native graph lists `[3,1271,1280]` as the immediate parents of 2.
This cut checks **1271**, independently of [the tracker leaf 1280](cerberus-bmc-parent-2-tracker-1280.md).
Lean does not check the native edge into 2 or the inference at 2. The native
observer remains the attribution boundary; the 55-leaf inventory is diagnostic.

Apply `tools/cerberus-bmc/typed-or-loaded-coverage-v1.patch` after the overlays
through `typed-or-pnvi-replay-v1.patch`. Use the pinned capture procedure in
[parent 1281](cerberus-bmc-parent-1281.md) with the PNVI and accessor cut flags
unset, `SILMARIL_BMC_TYPED_OR_LOADED_COVERAGE_CUT=1`,
`SILMARIL_BMC_TYPED_OR_REPLAY_TABLE=1`, and
`SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=698,1271`. This selects the existing
scoped prefix followed by the bounded propositional mode; 698 is not a
proved dependency of 1271. Split the v4 packet and run
`python3 tools/cerberus-bmc/test-loaded-coverage-1271.py PATH_TO_SPLIT_PACKET`.
No installed row, tracker, capture format, or solver call changes.

## Checked conflict and discharge

- The specified and unspecified tests are installed refs **417** and **419**.
  Both use the very same `Loaded_Int` operand **416**; the checker validates
  recognizer ordinals 0 and 1 on that ordered datatype schema. `Coverage1271.tests`
  uses the single `Replay.loadedDenote` for both tests. The two denotations
  say that `isSpecified` is respectively `true` and `false`, so their joint
  negation is impossible. They are not independent Boolean atom assignments.
- Def-axioms 1274, 1277 and 1279 and unit steps 1273, 1278 and 1276 are checked
  by the existing bounded propositional entailment checker. They carry the
  local hypothesis 1275/ref 7591, the negation of the final clause.
- Conflict 1272/ref 114 checks the exact negative parents 1273 and 1276 with
  the same operand. It carries three occurrences of the exact same local
  `(1275,7591)` and no asserted inputs. 1271 discharges one *distinct* local
  assumption and proves its positive clause at ref **7589**, with empty
  context and computed support **`[]`**. An assumption with a different
  ordinal but identical formula is not the same local assumption.

`Coverage1271.sound` uses checked replay with no global hypotheses.
`Coverage1271.together` combines it with the previously checked tracker
and 1281 conclusions in **one** replay assignment from the same captured
DAG and asserted section. Since coverage is a constructor law, it does not
need a native interpretation of the payload of operand 416, but it also
supplies no transfer theorem for that operand. The concrete ambient model,
query satisfaction and residual-interpretation limitations of the tracker
cut still apply. Parent 2 still needs parent 3, the exact final inference,
and the relevant native-input adequacy obligations. No false-root replay or
UNSAT result is claimed.

Controls reject a different same-sort operand, the wrong recognizer role,
the wrong conflict parent, a missing local assumption, a distinct local
with the same formula, and selection of the open conflict.
