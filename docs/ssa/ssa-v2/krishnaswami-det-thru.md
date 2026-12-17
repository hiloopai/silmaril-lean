# When can a return refinement be reversed?

[**Neel Krishnaswami**][notice] proves a converse for SC thread pools
in *ssa-v2* at `54a6cc9d1e617a33fcd017ce324b6fc3eac4483d`.
Given `LeRet c d`, his theorem `DetThru.conv` gives `LeRet d c` if
the upper tree `d` has the replay property, is nonblocking and cannot
diverge from any initial singleton pool. There is no separate
support condition on the input part.

Import [`Silmaril.SSA.KrishnaswamiDetThru.Thms`][api] and use
`SSA.V54a6cc9d.SC.Pool`. The [earlier converse][earlier] has different
premises. The [inductive effect][det] and the [independent replay
predicates][ind] keep their existing names. In particular,
`SSA.Pool.DetThru` is the earlier predicate on all solo empty endpoints.
Qualify the versioned name when using both libraries.

## What must replay?

The [definition][defs] tests every named, fitting singleton start at every
reservation `D₁ ⊇ D`, with a permutation action on observer states.

1. If a run with observer moves can empty the pool, there must be **some**
   run using only pool steps to `Cfg.done T t z r o`. The table `T`, thread
   name `t`, token `o` and observer state are unchanged.
2. **Every** step-only run to such a return must permit replay from its
   actual endpoint and final reservation. The observer can move again.
   `SSA.Pool.ShLeB387` transfers finite observations up to a permutation
   fixing `D₁` and preserves infinite runs. It has no joint-deadlock field.

There is no unconditional promise to terminate. At a fitting start with
a contextual end, `DetThru.not_div` rules out divergence.
`done_of_end` identifies the shape of every solo empty endpoint.
`done_unique` relates the values **and** returned parts by one
permutation fixing `D₁`. The final name sets may differ.

## Proof index

The labels refer to `notes/concurrent/invariant-safety.md` §7.14.
T1–3 and T7 all assume W1 for the separation algebra and equivariance
of the machine and assertion interpretation.

| Claim | Public theorem | Further premises |
| --- | --- | --- |
| T1, replay for an embedded base tree | [`DetThru.thrF`][base] | No invention of names, locality of every base action, no base action returning an empty set of successors, support of the tree in `D`, and `M.Det b {p.1}`. |
| T2, inherit replay down `LeRet c d` | [`DetThru.of_le`][order] | Replay for `d` and `NbR` with empty stop post for **c**. |
| T3, forget private names | [`DetThru.forget`][order] | Replay at `D ∪ s` and support of the tree in `D`. Enlargement by `mono` needs no machine laws. |
| T7, reverse `LeRet c d` | [`DetThru.conv`][order] | Replay and empty-stop `NbR` for **d**. Nondivergence of **d** is quantified over all observers, tables, tokens, states and reservations extending `D`, even without `Start` or `Fits`. |
| Choice has two incompatible solo returns | [`Machine.Sched.leRet_ret_flip`, `not_detThru`][flip] | W1, equivariance, no invention and no blocked base steps. The negative theorem also needs `HasStart` at the given part. |

The choice lemmas live under `SSA.V54a6cc9d.Machine.Sched`.
Each fixed result refines the choice. Replay would relate the two
distinct results by a permutation, which fixes both. The start premise
rules out a vacuous replay test. This refutes replay **for flip**.
This pin contains no T4–6 proofs for sequencing, loops or the general
implication from inductive `DetR` to replay. Krishnaswami proves
all three in the [later release at `b0560279`](krishnaswami-det-thru-all.md).

## Try the standard heap

Silmaril’s [checked client][client] also composes T1 and T7, deriving
upper nonblocking from the validity already carried by `LeRet`.
For choice, any heap with an empty token admits a fitting start.

```lean
module

import Silmaril.SSA.KrishnaswamiDetThru.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.FlipAx.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

open SSA SSA.Nom SSA.SepAlg SSA.Designated.SC.Std
open scoped SSA.ProdAlg

example {A : Type} [DecidableEq A] [Infinite A] (D : Finset A) (w : Heap A) :
    ¬ V54a6cc9d.SC.Pool.DetThru (model A).Mt (thr A).sem D
      (Tree.thrF (Tree.op (flipS A).ch)) (w, emp) :=
  V54a6cc9d.Machine.Sched.not_detThru (flipS A) Heap.w1 mt_equivariant mt_noInvent
    (thr A).sem_smul mt_not_blocked (V54a6cc9d.SC.Pool.hasStart_emp _ _ _ D w)
```

## Provenance and checks

The [source manifest](delta-det-thru.tsv) gives SHA-256 hashes and imports
for the entire Lean delta since `990f4482`. The Git trees at this pin are
`b0e8a9426031634f558b21002efee970bc22342e` for `lean/` and
`148e27dd7e7edb817710958dabfc71d4245ec9b7` for `notes/`.
The umbrella exports the four additions to `lean/SSA/SC.lean`. The
[original port][notice] at `80df7eaef18731316a51ccf036a32b6eb662b033`
is unchanged.

For all 39 public names, insert `V54a6cc9d` after `SSA` in the source
name. The seven private helpers stay in the proof module. Silmaril
adapts imports, field notation and historical names, including
`ShLeB387`, `GoodRev`, `SafeDTotRev` and `RunsFirstNoAct`.
After this translation, all 39 types and all three definition bodies
agree with the source. The type of `forget` uses definitionally equal
spellings of finite-set union. The proof bodies are checked by replay.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiDetThru.Thms \
  +Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms \
  +Silmaril.SSA.KrishnaswamiDesignations.Std.FlipAx.Thms \
  +Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/DetThru.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 4 KrishnaswamiDetThru
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiDetThru.Thms
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiDetThru/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiDetThru/Thread/DetThru/Defs.lean
[base]: ../../../Silmaril/SSA/KrishnaswamiDetThru/Thread/DetThruThr/Thms.lean
[flip]: ../../../Silmaril/SSA/KrishnaswamiDetThru/Thread/DetThruFlip/Thms.lean
[order]: ../../../Silmaril/SSA/KrishnaswamiDetThru/Thread/DetThruOrder/Thms.lean
[earlier]: krishnaswami-det-conv.md
[det]: krishnaswami-det-runs.md
[ind]: comparisons/deterministic-through.md
[client]: ../../../tests/ssa/krishnaswami/DetThru.lean
