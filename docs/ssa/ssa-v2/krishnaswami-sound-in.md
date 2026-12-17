# Which total relation does soundness use?

[**Neel Krishnaswami**][notice] proved the generic induction and its
three applications in *ssa-v2*, revision
`8360033b656a3b51a45fcdc93550dac5f49a034f`. The change lets a proof
use the safety relation of its own total mode. It leaves the meaning
of the SC and RA soundness conclusions unchanged.

The [source index](delta-sound-in.tsv) covers the complete change
from `d15f413c1839f5a8b212e7e273a8cf17f6c6e4cc`.
The Git trees at this revision are
`1eec88b9b1ce25f7357a9ebb5ee7c45b36d1b725` for `lean/` and
`685efb303ff0edffa64e2c7d9edf3f70da024fb1` for `notes/`.
See `notes/concurrent/invariant-safety.md` §7.12, “The total mode
in the induction”, and `notes/concurrent/total-runs.md` §10.7.

## What still needs proof?

The generic induction is step (1) of §7.12 at this revision.
Applying it with hereditary total safety (T⇓) requires an instance
of the moded safety interface and discharge of its law and
determinism premises. In particular, a local tree may be below a
witness with threads. Local syntax alone does not supply the
ordinary total triple used in the two fork laws. Krishnaswami calls
this missing implication `TotClLocalEnds`. This revision does not
establish all of (P6).

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
