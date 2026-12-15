# Neel Krishnaswami’s SSA formalization

Neel Krishnaswami wrote the upstream Lean development, proofs and explanatory
text in *ssa-v2*. This adaptation is published with his permission.
The source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`, with Git tree
`5f1180ec3dd48029f7b7350435f90ed3260acfcc` for `lean/`.

The pinned repository contains no license file. We do not infer a separate
upstream license or claim authorship of the original work. Citations in the
source refer to the accompanying notes in `notes/`
and the works cited there. Third-party works retain their own attribution
and terms. No paper files are included.

Silmaril contributors adapted the import paths, module visibility and proof
layout for Silmaril's Lean and Mathlib versions. The upstream declaration
namespace is `SSA`. For `lean/SSA/X/Y.lean`, the public import is
`Silmaril.SSA.Krishnaswami.X.Y.Thms`.
The [guide](../../docs/projects/ssa-krishnaswami.md) identifies the public
results, their assumptions, Silmaril's changes and further references.
