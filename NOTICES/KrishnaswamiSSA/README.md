# Neel Krishnaswami’s SSA formalization

**Neel Krishnaswami** wrote the upstream Lean development, proofs and explanatory
text in *ssa-v2*. This adaptation is published with his permission.

## Default import

Use [`Silmaril.SSA.KrishnaswamiAtomic.Thms`](../../Silmaril/SSA/KrishnaswamiAtomic/Thms.lean)
for revision `d0f15269497719d2a8091ced09a7ffb75c61d348`, with Git tree
`1ba8b370686382b0b6b6dd7f6d757c5d9137a9db` for `lean/`. The
[import guide](../../docs/projects/ssa-krishnaswami-atomic.md) explains
atomic pool safety, contextual equality and the changes since `97309f8`.
It includes a source index, examples and commands to check the proofs.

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
| `97309f8` | [Marked calculus and descriptive names](../../docs/projects/ssa-krishnaswami-marked.md) and [separation-logic comparison](../../docs/projects/compilers/ssa-v2/comparisons/revisions-dec16.md) |
| `59941fd` | [Atomic fault freedom and erased equations](../../docs/projects/ssa-krishnaswami-599.md), with the same Lean sources as `d0f1526` |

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
