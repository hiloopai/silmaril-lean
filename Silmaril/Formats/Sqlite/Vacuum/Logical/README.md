# Logical VACUUM replay

Import Logical.Thms separately from executable code. Each successful replay
returns the witness consumed by clusterReplay or denseReplay. Both conclude
TopSound through ObservationBridge. The partial mathematical reader chooses
a certified projection, returning none without a witness. clusterObserved
and denseObserved show agreement with every certificate using deterministic
whole-image reading, binding and projection. Clustered input includes the
source/target profile tag. Dense metadata is provably empty.

Equivalent compares declaration profiles and all declared column arrows
along one bijection of finite row occurrences. Preserves requires that same
witness to respect the identity policy. No pages, roots, record bytes or
traversal order occur in Equivalent. The clustered tag denotes exactly
STRICT t(a INTEGER,v INT,b INT) WITHOUT ROWID, primary (b,a), ix(v,a),
ascending binary. Column flags describe explicit constraints. Key components
are non-null by construction. Certificate.profile fixes names and shape.
keyInjective uses the checked absence of duplicate ordered key tuples.
Certificate.strict and Certificate.sorted certify index order and
correspondence separately on each image.

Dense retains bound SQL and column descriptors. Ranked uses signed source
order and the checked one-based ranks and identical payloads. Equal encoding
and payload imply equal partial integer reads, distinguishing undefined,
NULL and signed values. This proof does not establish decoder totality.
Aliases are excluded by the binding flags. Queries exposing implicit IDs
can change.

Use checkedCluster or checkedDense? when defined values are required.
Checked carries executable before/after projections, proofs of both byte
denotations, contract acceptance derived from the replay theorem, and Total
on both sides. Total requires the outer option to be present at every row
and declared column. clusteredTotal proves this directly for the three
fields. checkedDense? scans both projections and returns none on any
undefined read. This additional check is conservative. We have not proved
that every dense replay passes it. It adds no schema or constraint checks.

Limits, integrity and fit on logical tables mean existence of a certified
representation under the supplied traversal limits. Actual image checks live
in the reader witnesses. No extra size bound, compaction, SQLite execution
provenance, general SQL equivalence or correctness of the native compiler is
claimed. Native regressions exercise the executable checkers, not classical
choice.

VACUUM_LOGICAL=1 enables LogicalSmoke on the existing SQLite fixture
pairs without adding proof imports to the production executable. It compares
all 480 clustered rows on both sides with SQLite's primary scan, and checks
dense values (7, 7, NULL) and IDs (-9, 0, 17) → (1, 2, 3). The adapters'
proof fields are erased at runtime.

Run these checks from the repository root with the pinned dependencies.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.Logical.Thms +Silmaril.Formats.Sqlite.Vacuum.Thms sqlite_vacuum_lean
lake env lean -DwarningAsError=true tests/formats/sqlite-vacuum/Logical.lean
VACUUM_LOGICAL=1 bash tests/formats/sqlite-vacuum/run.sh
```
