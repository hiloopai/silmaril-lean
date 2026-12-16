# Neel Krishnaswami’s concurrent determinism rule (L3d)

**Neel Krishnaswami** designed the concurrent calculus in *ssa-v2* and
proved the segment and typed-tree results used here. The pinned revision is
`80df7eaef18731316a51ccf036a32b6eb662b033` (root tree
`f608b75ea0f8c34a7a320e0a0e6316d376f73f3f`). See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [guide to the pinned sources](../ssa-krishnaswami.md) for third-party
provenance. The port and its judgements are unchanged.

Import [`Silmaril.SSA.DeterministicRule.Thms`](../../../Silmaril/SSA/DeterministicRule/Thms.lean).
The new names are in `SSA.DeterministicRule`. The
[definitions](../../../Silmaril/SSA/DeterministicRule/Defs.lean) and
[proofs](../../../Silmaril/Proofs/SSA/DeterministicRule/) extend
[L3d](ssa-v2/concurrent.md) and implement [decision 34](ssa-v2/corrections.md).

## What the rule needs

The premise `r ≲ r′` is the equation `choice r r′ = r′`. The ghost choice
inhales the empty resource and can select either branch. From this equation
and the following typings, `Der.det` concludes `r = r′` at the same
precondition, label type and equation flag.

| Region | Mode | Required effect predicates |
| --- | --- | --- |
| Left | Partial | Nonblocking |
| Right | Total | Deterministic and nonblocking |

The pinned `notes/concurrent/equations.md` §§4.10–4.11 displays a
same-thread-formers premise and says determinism supplies nonblocking.
`notes/concurrent/theorems.md` L3d and `lean/SSA/Conc/EqTEqDetLe.lean`
already give the stronger semantic argument with right nonblocking explicit.
Krishnaswami added the corrected constructor to `lean/SSA/Conc/Rules.lean`
at `afa21454685c8a83d48bf0e5279d93bd6fc13f98`. The file is identical at
`eecd29cc429be8559cd029a8b8d588ac55e7327a`. We use its premises, including
the absence of any comparison of thread formers, in a separate family.

## Why the premises matter

The examples use Krishnaswami’s two-state machine in
`lean/SSA/Thread/PsiRoLaws.lean`. Its token belongs to the **machine
state**. Embedded examples can start with no **thread tokens**.

| Omitted hypothesis | Witness at the held token | Lean result |
| --- | --- | --- |
| Left nonblocking | `take; return ()` refines `return ()` but never exits | New `take_blocked`, `det_without_left_nb_false`, `take_pool_strict` |
| Right nonblocking | `return ()` refines `free; take; return ()`. An environment can take the released token. | Krishnaswami’s `Machine.DetCounter.det_false`, `not_psiNb_freeTake` and new `freeTake_not_diverges` |
| Right totality | Divergence refines release followed by divergence. The environment distinguishes them. | Krishnaswami’s `Machine.DetCounter.det_nb_false` in `lean/SSA/Thread/DetCounterDiv.lean` |

In the first row, every fitting frame leaves the token held. The action
returns `some ∅`, so it blocks without faulting. Every finite run leaves the
tree and its part unchanged. Return can follow the same environment moves,
including infinite runs. Its immediate exit separates the two. With both
name sets empty, all other hypotheses of
`Machine.RefNom.agreeNom_of_det_total` in `lean/SSA/Thread/DetTotal.lean`
hold. The strict pool order includes safety of both embedded trees.

At the level of **annotations**, `det_effect_without_nb` derives a total
typing for a return in the pinned standard model. Weakening its effect
preserves `det` and forgets `nb`. The return itself never blocks.

## Using the extension

- `Der.ofCDer` and `Der.ofOn` embed original derivations. `Der.step`
  applies any pinned `Ref.CStep` to extended premises. Use `Der.det`
  recursively, including below congruences and `eqEffectReg`.
  `Der.det_effect` transfers the right effect to the partially typed left.
- `Der.sound_inner` and `Der.sound_pool` interpret every typing and both
  forms of inner equation. `Inner` allows both typing modes and selects
  flag `false` for equations, excluding thread and lock laws. Terms may
  still contain thread nodes. The generic results use equivariance, no
  invented names, W1 and W2, local actions, precise lock formulas, valid
  specifications and validity of signature equations at typed equality.
- `Der.std_inner`, `Der.std_pool` and `Der.std_eq` discharge these
  hypotheses in the standard heap model. For regions, `Der.std_eq`
  gives `Ref.TEqAt` and `Ref.PoolEqAt` together.

The new soundness proof translates inner derivations into the pinned
`Ref.CDer`. At each `det` node it first interprets the three subderivations,
then applies Krishnaswami’s `Ref.teqAt_det`. Only the translation target
admits extra signature equations, each carrying a proof of `TEqAt`.
The public `Der` has no rule for importing semantic equalities. Ordinary
steps reuse `Ref.CDer.sound_inner` and `Ref.keepsEff_ofTEq`. The
[unbounded P7 bridge](../ssa-pool-bisim.md) supplies pool equality at
every input, including divergence and infinite environment runs.

### A premise given only as pool equality

`sequential_det` accepts `PoolEqAt (choice r r′) r′ P` directly. Both
denotations must be embedded model trees (`Sequential`). For each input
heap the precondition must also contain a part with that heap and empty
thread tokens. The observation token may differ. This covers token-free
preconditions and `⊤`. `Sequential.choice` constructs the embedded
choice. `ref_of_pool_choice` uses Krishnaswami’s
[P9b converse](../ssa-krishnaswami-extensions.md) to recover first-segment
refinement, then the repaired rule gives both typed and pool equality.

The unrestricted forward implication `pool_of_typed` needs neither of
these restrictions. There is no claim here that arbitrary pool equality
preserves effects, that a pool-only premise suffices for arbitrary thread
nodes, or that every equation at flag `true` is sound. The closed-program
outcome claims of T5 are separate.

## Checked example and reproduction

In the standard model, `exhale_choice` derives the choice premise from
the original ghost laws and sum-η. The two programs differ by an exhale
of the empty resource. `exhale_eq` applies `det` and `exhale_effect`
reuses the equation in `eq-effect` to obtain the read-only predicate.
This works at any precondition, including `⊤`.

```lean
import Silmaril.SSA.DeterministicRule.Thms

open SSA SSA.Ref SSA.DeterministicRule
open scoped ProdAlg

example : PoolEqAt (exhaleEmp (SSA.Std.thr ℕ) [])
    (CTm.retUnit (SSA.Std.thr ℕ) []) .top :=
  (exhale_eq (Assn.top : CAssn (SSA.Std.thr ℕ) [])).std_eq.2

#print axioms det_without_left_nb_false
#print axioms take_pool_strict
#print axioms Der.std_eq
#print axioms sequential_det
```

```sh
lake build --wfail +Silmaril.SSA.DeterministicRule.Thms
make check CHECK_TARGETS=+Silmaril.SSA.DeterministicRule.Thms
lake env bash -ec '
  for m in Silmaril.SSA.DeterministicRule.{Defs,Thms} \
    Silmaril.Proofs.SSA.DeterministicRule.{Blocked,Derivation,Example,Pools}
  do LEAN_NUM_THREADS=1 leanchecker "$m"
  done'
```
