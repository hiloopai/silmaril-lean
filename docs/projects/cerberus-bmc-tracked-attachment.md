# Attaching the exact tracked query to the parent-1281 inputs

Use the unchanged split v4 packet from [parent 1281](cerberus-bmc-parent-1281.md)
and run `python3 tools/cerberus-bmc/test-tracked-attachment.py PATH_TO_SPLIT_PACKET`.
There is no new solver call or capture format. The checker pins the installed
queue's exact fixed rows 172/ref 633 and 173/ref 634, slot **1315/ref 7572**,
its implication on **7506** and **7571**, the negation leading to conjunction
**7570**, and all 21 ordered item references. It reads the separately recorded
activation as the same nullary Boolean head at ref **7506** (`negated_vcs!191`),
not as the wrapper or an assumed bit. These checks do not enlarge the computed
support of parent 1281.

## What the attachment provides

- `Tracked.leaf` reads both checked slot formulas and the tracker operation
  from the same packet-indexed UFLIA interpretation. Other complete sorted
  Boolean terms use a single supplied residual interpretation. That residual
  is keyed by term, not by asserted row or proof node.
- `Tracked.value` interprets slot 1315 with ordinary implication, negation and
  conjunction, over the ordered items in that same leaf interpretation.
  `Tracked.Holds` asks that the captured packet evaluate to true: all installed
  rows, **and** the effective activation. `Tracked.inactive` proves that a
  false tracker makes the wrapper vacuously true but fails `Holds`.
- `Tracked.conditions` obtains the two ambient slot premises from `Holds`
  rather than assuming their truth separately. It also obtains activation and
  falsity of the 21-item conjunction. It requires no PNVI constructor law.
- `Tracked.parent_from_query` additionally needs pointer and address projections
  that send the ambient allocated operation on `(z, a)` to the typed constructor
  `allocated z (projectAddress a)`. This is `Native.Coherent` for the very same
  reduct. A PNVI interpretation with those carriers and that constructor
  supplies this law; arbitrary UFLIA interpretations do not. No native
  interpretation of the proof-only null head is asserted by this result.

This is a partial interpretation of the installed query, not a proof that
its residual values agree with native operations or that an ambient model of
it exists. A later transfer from a native-query model must preserve the
ambient head assignments, provide operation coherence, and justify each
further needed residual term from that same model. Parent 2 can extend the
shared interpretation on its checked dependencies; it must not assign
separate truth to reused heads or infer support from the 55-leaf inventory.
No false-root replay or UNSAT theorem is claimed.

Controls reject a renamed same-sort tracker, reordered conjunction children,
and an asserted activation that names the wrapper instead of the tracker.
