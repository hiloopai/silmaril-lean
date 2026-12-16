# Neel Krishnaswami’s SSA formalization

**Neel Krishnaswami** wrote the upstream Lean development, proofs and explanatory
text in *ssa-v2*. This adaptation is published with his permission.

## Default import

Use [`Silmaril.SSA.KrishnaswamiMarked.Thms`](../../Silmaril/SSA/KrishnaswamiMarked/Thms.lean)
for revision `97309f8c929aee0ccab39a114e09bae142cdadc1`, with Git tree
`80a6d4d053f55f5a340982478d80ca0caec90b90` for `lean/`. The
[marked calculus guide](../../docs/projects/ssa-krishnaswami-marked.md)
gives examples with names such as `SSA.Marked.Ref.CTm`, a source index
and commands to check the proofs. See the
[comparison at this revision](../../docs/projects/compilers/ssa-v2/comparisons/revisions-dec16.md)
for the separation logic and differences from the original calculus.

## Original import

The original source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`, with Git tree
`5f1180ec3dd48029f7b7350435f90ed3260acfcc` for `lean/`.

Import `Silmaril.SSA.Krishnaswami.Thms` for that version. Its
declaration namespace is `SSA`. For `lean/SSA/X/Y.lean`, the public import is
`Silmaril.SSA.Krishnaswami.X.Y.Thms`.
The [original guide](../../docs/projects/ssa-krishnaswami.md) identifies the public
results, their assumptions, Silmaril's changes and further references.

## Other versions and attribution

| Revision | Guides |
| --- | --- |
| `dc29232` | [Proofs for the original calculus](../../docs/projects/ssa-krishnaswami-extensions.md) and [revised calculus](../../docs/projects/ssa-krishnaswami-revised.md) |
| `418a92e` | [Release/acquire histories, scheduler and total laws](../../docs/projects/ssa-krishnaswami-dec16.md) |
| `b387723` | [Thread and lock laws](../../docs/projects/ssa-krishnaswami-b387.md) |
| `9ba67f0` | [Marked terms, safety and erasure](../../docs/projects/ssa-krishnaswami-9ba.md) |
| `59941fd` | [Optional later extension with atomic fault freedom and erased equations](../../docs/projects/ssa-krishnaswami-599.md) |

Silmaril contributors adapted the imports, names and proof layout for
Silmaril's Lean and Mathlib versions. The
[bridges](../../docs/projects/ssa-krishnaswami-bridge.md) and
[corrections](../../docs/projects/compilers/ssa-v2/corrections.md)
distinguish independent results from Krishnaswami's proofs.

The original pinned repository contains no license file. We do not infer a
separate upstream license or claim authorship of the original work. Citations
refer to the accompanying `notes/` and their
[references](../../docs/projects/compilers/ssa-v2/papers.md).
Third-party works retain their own attribution and terms. No paper files are included.
