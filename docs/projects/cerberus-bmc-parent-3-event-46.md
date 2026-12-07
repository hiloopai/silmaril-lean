# Cerberus parent 3: Event tester reflection at node 46

This slice checks the `46 ← [47]`, `47 ← [48,49,50]` branch of
`45 ← [46,51]`. The packet still selects closed node 13 and also checks
scoped node 37. No accepted result at 51 or 45 is assumed.

| Row | Ref | Ordered native parents | Computed local context | Computed asserted support |
| --- | ---: | --- | --- | --- |
| 48 (datatype theory lemma) | 7598 | `[]` | `[]` | `[]` |
| 49 (hypothesis) | 7599 | `[]` | `[(49,7599)]` | `[]` |
| 50 (hypothesis) | 7596 | `[]` | `[(50,7596)]` | `[]` |
| 47 (unit resolution to false) | 114 | `[48,49,50]` | `[(49,7599),(50,7596)]` | `[]` |
| 46 (lemma) | 7600 | `[47]` | `[]` | `[]` |

Ref 1022 is `rf_inv!155(#E_2)` with argument ref 664. The equality ref 1811
orders 1022 before constructor ref 661 (`#E_3`), and the proof-local tester
7596 tests the same 1022 for ordinal 3. Row 48 is `equal ∨ ¬tester`, whereas
46 is `¬tester ∨ equal`. The full Event schema and ordered child refs are
checked. The reusable tester-reflection rule uses the exact nullary
constructor/tester ordinal; `discharge-two` checks both exact local pairs
and propagates the conflict's asserted support, rather than removing input
support along with the assumptions.

`Replay.eventDenote` interprets the exact nullary constructors and RF inverse
on one carrier. The tester, Event equality, and `guard!162` use that same
value. `Scoped.event_guard_congr` proves semantic congruence for this typed
head and profile. It is not acceptance of row 44: the actual premise at
45 has not been replayed. The carrier is not claimed exhaustive; the slice
proves no general Event coverage or native evaluator correspondence.

## Remaining native edges

The open path is `51 ← [52,480,899]`, `45 ← [46,51]`, `44 ← [45]`,
`43 ← [44]`, `42 ← [43]`, `36 ← [37,42]`. Nodes 46 and 37 are checked on
one wire, but the inference at 36 is not. The other direct branch
`18 ← [19,20]`, conflict `17 ← [18,36]`, discharge `16 ← [17]`, and
`12 ← [13,16]` remain open. The parent-3 path above 12, parent 2, the
false root, and native input transfer are unchanged.

## Node-16 coverage inventory (diagnostic)

Walk ordered native parents from 16 and count each reached ordinal once.
Intersect that set with the union of row ordinals in the bounded Boolean,
accessor, PNVI, Loaded coverage, and this Event capture's replay tables.
The input proof bytes match across those captures. Union membership means a
row was replayed in at least one slice, with its own checked support/context;
it is not a proof over the union or an estimate of closed rows. The last
column shows missing rows, not necessarily unsupported rule implementations.

| Native rule | Reachable | In replay union | Missing |
| --- | ---: | ---: | ---: |
| rewrite | 192 | 100 | 92 |
| unit-resolution | 184 | 24 | 160 |
| mp | 100 | 26 | 74 |
| monotonicity | 90 | 21 | 69 |
| def-axiom | 77 | 30 | 47 |
| trans | 68 | 23 | 45 |
| th-lemma | 67 | 3 | 64 |
| symm | 53 | 3 | 50 |
| trans* | 49 | 2 | 47 |
| asserted | 46 | 46 | 0 |
| hypothesis | 39 | 4 | 35 |
| lemma | 25 | 2 | 23 |
| iff-true | 6 | 1 | 5 |
| and-elim | 3 | 1 | 2 |
| iff-false | 2 | 0 | 2 |
| commutativity | 1 | 0 | 1 |
| **Total** | **1002** | **286** | **716** |

* **Immediate structural reuse:** 13 missing non-leaf rows already have all
  parents in the diagnostic union: 9 monotonicities, 2 symmetries and 2 unit
  resolutions. Eight of those monotonicities are Boolean `and`/`or`
  congruence, including wide formulas; one is `get_Int` congruence. Prefer
  an operand-wise congruence/ordered-clause batch over increasing the
  general truth-table atom cap or adding ordinal-specific Boolean rules.
* **Theory seeds:** 53 missing theory rows are premise-free. Overall the 64
  missing theory rows are 28 datatype and 36 arithmetic (19 `triangle-eq`,
  6 `farkas 1 1`, 11 unannotated). Reusable Int normalization, ordered
  equality-chain checking (including Int and `Loaded_Int`), and typed
  datatype projection/recognizer lemmas would supply parents to downstream
  unit resolution and MP, the two largest combined groups after rewrites.
* **Datatype priorities:** among missing datatype theory rows, conclusion
  terms mention Event constructors in 10, `Loaded_ty` in 7 and `Loaded_Int`
  in 6 (overlap allowed). Event constructors occur in 486 missing rows
  overall; this mostly measures their pervasive occurrence as UF operands,
  not missing constructor laws. `Loaded_ty` testers occur in 91 missing
  rows, `Loaded_Int` testers in 87, and `_base_Loaded_ty` testers in 36.
  For the immediate node-51 cut, inspect Event coverage and exclusions at
  52/480/899 before widening the interpreter; those sub-cones have
  431/436/126 nodes respectively and overlap. None of these counts measures
  native input adequacy or proves all such nodes need the same rule.

## Reproduction

Use the pinned node-37 runbook and add
`tools/cerberus-bmc/typed-or-event-v1.patch` after the local-guard overlay.
Set `SILMARIL_BMC_TYPED_OR_EVENT_CUT=1` in addition to its two flags, and set
`SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=698,13,37,46,13`. The observer matches
recognizer and constructor declarations and operands by live identity;
Lean checks their exact roles independently. Split the bundle and run
`python3 tools/cerberus-bmc/test-event-46.py PACKET`.

Bundle SHA-256 (both captures):
`80d6c3f0315ff228d72a487a24c2112679fd6c1e656461be2ee574cf1cdd9469`.
The original DAG, proof, assertions, and installation bytes match the
node-37 run. Turning the Event flag off and restoring the node-37 target
reproduces its entire bundle. No additional solver call is made.
