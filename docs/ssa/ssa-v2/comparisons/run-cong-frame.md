# Framing SC run equivalence

[**Neel Krishnaswami**][notice] proposes this congruence in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, stage 2, row 3, at
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
**`SSA.Pool.EquivRet.frame_runs` proves the row.** If two threads
are equivalent on runs at part `p`, they remain equivalent at every
`pf` with `Join p f pf`. The initial known names `D` stay the same.

These are new Silmaril proofs dated 17 December 2026. They use
Krishnaswami’s [order][order], [simulations][sims] and [triple rule][triple].
His [stage 1 theorem][old] takes two extra structural safety proofs.
The four corresponding files in `lean/SSA/SC/Thread/` are unchanged
at the cited revision. The new proof uses no conversion to `SafeD`.

Krishnaswami subsequently supplied [his own proof at `8126df13`](frame-8126df13.md).
It also frames the four observations and deadlock separately. Both
proofs can be imported together. The names below still select the
independent Silmaril proof.

| Source obligation | [Public API][api] | Hypotheses |
| --- | --- | --- |
| Move the frame back to the thread on both sides of a pool comparison | `SSA.RunCong.Frame.transport` | Two [related states][rel] at the same observer state and a five-clause `PoolLeR` beside the framed observer |
| Frame the order in one direction | `SSA.Pool.LeRet.frame_runs` | `W1`, equivariance of formula satisfaction, `LeRet` at `p`, and `Join p f pf` |
| Frame mutual refinement (row 3) | `SSA.Pool.EquivRet.frame_runs` | Same, with `EquivRet` at `p` |

The stop post is empty for the distinguished thread. This does not
require termination or exclude deadlock. The two `ValidRuns` fields
of `LeRet` supply the needed invariants. There is no separate
support hypothesis on `f` at `D` or equivariance premise on the
machine. The theorem uses the standard nominal instances on actions,
replies, formulas and results.

## How the proof moves the frame

1. At each [fitting start][threads], move `f` from the thread into
   the observer. By `W1`, the names known at that start already
   include the support of `f`. Both trees fit the same observer.
   Each run validity gives `FrSound` there because the principal
   cannot reach `stop`.
2. [Transport the five observations][pools] by `frame_sim_of`
   and `unframe_sim_of` at `frInv_sound`. At completion the
   returned part with the frame is uniquely determined, including
   when the observer has already taken the result. Projection
   preserves the observer state for finite coverage and divergence.
   The simulations also transfer infinitely marked runs.
3. For a reachable deadlock, follow the run in one direction and
   use the **opposite** simulation to rule out a next transition.
   The relation preserves the live thread ids. The framed observer
   therefore sees a deadlock with a nonempty pool, and the same
   argument transports the matched deadlock back.

## Use the frame field with a return post

Save this as `Client.lean`. The first two conjuncts retain an arbitrary
indexed return post by `ValidRuns.frame`. The third needs only the
equivalence and the join. This is the frame field required of the
stage 2 interface, independent of bind and iteration.

```lean
import Silmaril.SSA.RunCong.Frame.Thms

open SSA Nom Pool SepAlg
open scoped Pointwise ProdAlg

universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A}
  {c c' : Tree (thrSigF A F S).R X} {p f pf : Part A W F}

example (hW : NomSepAlg.W1 A W)
    (hsem : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    {Q : Finset A → Set (X × Part A W F)}
    (a : ValidRuns M sem Q (fun _ => ∅) D c p)
    (b : ValidRuns M sem Q (fun _ => ∅) D c' p)
    (e : EquivRet M sem D c c' p) (j : Join p f pf) :
    ValidRuns M sem (Machine.framePostD Q f) (fun _ => ∅) D c pf ∧
    ValidRuns M sem (Machine.framePostD Q f) (fun _ => ∅) D c' pf ∧
    EquivRet M sem D c c' pf :=
  ⟨a.frame hW hsem j, b.frame hW hsem j, EquivRet.frame_runs hW hsem e j⟩

#print axioms SSA.Pool.LeRet.frame_runs
#print axioms SSA.Pool.EquivRet.frame_runs
```

```sh
m=Silmaril.SSA.RunCong.Frame.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[sims]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolFrameRun/Thms.lean
[triple]: ../../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidFrame/Thms.lean
[old]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLeRFrame/Thms.lean
[api]: ../../../../Silmaril/SSA/RunCong/Frame/Thms.lean
[rel]: ../../../../Silmaril/SSA/RunCong/Frame/Defs.lean
[threads]: ../../../../Silmaril/Proofs/SSA/RunCong/Frame/Threads.lean
[pools]: ../../../../Silmaril/Proofs/SSA/RunCong/Frame/Pools.lean
