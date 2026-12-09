------------------------- MODULE SqliteRepresented -------------------------
\* TLC driver for the SqliteFileCommit oracle: start from every represented
\* state of FState Unit so the dump contains the complete q_step relation.
EXTENDS SqliteFileCommit

Represented == done \in BOOLEAN /\ db \in 0..2 /\ journal \in 0..2
=============================================================================
