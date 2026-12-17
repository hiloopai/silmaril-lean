# Neel Krishnaswami’s SC frame proof on valid runs

[**Neel Krishnaswami**][notice] proves stage 2, row 3 of *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, at
`8126df13fd7b8f69cf597de1799b8d776816a75c` (17 December 2026).
**Two threads equivalent at part `p` remain equivalent at any
`pf` with `Join p f pf`, at the same initial reservation `D`.**
The order includes joint deadlock with a live thread.

## Choosing the proof

| Import | Names and provenance |
| --- | --- |
| [`Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms`][api] | Krishnaswami’s eight theorems and [frame relation][defs] in `SSA.Pool.Frame8126df13`. The original `SSA.SC.Pool` names resolve to these declarations. |
| [`Silmaril.SSA.KrishnaswamiFrameRuns.Thms`][root] | Full versioned import, extending the [sequencing release][bind] at `952b94c` by this one source topic. |
| [`Silmaril.SSA.RunCong.Frame.Thms`][independent] | The [independent Silmaril proof][earlier] of the proposal at `212a869c`. It still owns `SSA.Pool.LeRet.frame_runs` and `SSA.Pool.EquivRet.frame_runs`. |
| [`Silmaril.SSA.RunCong.Frame.Compatibility.Thms`][bridge] | Both proofs. `SSA.RunCong.Frame.frRelR_eq` identifies the two relations by reflexivity. `SSA.Designated.SC.RunCong.frame8126df13` supplies the author’s proof to the [SC equality interface][interface]. |

Use `SSA.SC.Pool.EquivRet.frame_runs` to select Krishnaswami’s proof
explicitly. The two imports use the same `SSA.Pool.EquivRet` type.
Neither proof uses the other. The compatibility lemmas and [client][client]
are Silmaril additions dated 17 December 2026.

## What the author proves

All names below have the prefix `SSA.SC.Pool`. The rules for observations
and the order use W1 (a join’s support is the union of the two supports)
and equivariance of formula satisfaction. They do not require machine
equivariance, locality, nonblocking or that `D` support the frame.
The distinguished thread has an empty stop post. This permits divergence
and deadlock.

| Declaration | Role in the [proof][impl] |
| --- | --- |
| `Start.framed_of_fits` | At any fitting start for `pf`, the observer can take `f`. The names known at that start already support the frame. |
| `ValidRuns.frSound`, `FrRelR` | Run validity rules out faults and principal stops at reached states. This is the invariant while the principal is live. |
| `frame_reach_runs`, `unframe_reach_runs` | Replay finite runs with the frame on either side of the thread–observer split. |
| `ShowsLeS.frame_runs` | Frame the first four observations, including the exact completion endpoint. The two validities may use different indexed return posts. |
| `ShowsStuckS.frame_runs` | Frame deadlock alone. Follow a run with one simulation and exclude a next step with the reverse simulation. The pool stays nonempty. |
| `LeRet.frame_runs`, `EquivRet.frame_runs` | Combine both observation rules with `ValidRuns.frame`, then apply the resulting order in both directions. |

## Using the author’s proof at the original post

The existing D10 rule keeps the frame in the return post of
`PoolRelRuns`, the equality used in the [choice laws](run-cong-choice.md).
Pass the versioned witness for its frame field as follows.

```lean
import Silmaril.SSA.RunCong.Frame.Compatibility.Thms
import Silmaril.SSA.RunCong.Interface.Thms

namespace SSA.Designated.SC
open Nom SSA.Designated.Ref

example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : SSA.Designated.Ref.Model A B W}
    {T : ThrModel I.toInterpretation N} (hw : NomSepAlg.W1 A W) :
    RunCong.FrameRule T (PoolRelRuns T) :=
  PoolRelRuns.frame_of hw (RunCong.frame8126df13 hw)

end SSA.Designated.SC
```

## Source and checks

The source file is `lean/SSA/SC/Thread/PoolLeRFrameRuns.lean`,
Git blob `9deae8057e3be320c0a38877597c92a20d40babd`. See the
[SHA-256 inventory][delta] and [declaration map][names]. Silmaril
adapted the imports and namespaces, split statements from proofs and
wrote out method calls whose receiver type lives in the common library.
A comparison with a separate elaboration of the pinned file matched
the nine public signatures and the implementation terms, including
three private helpers, up to renaming.

The public client checks all nine exports and the independent owners.
It mixes the two order proofs and applies the independent pool transport
to Krishnaswami’s relation. Run these checks from the repository root.

```sh
r=Silmaril.SSA.KrishnaswamiFrameRuns.Thms
c=Silmaril.SSA.RunCong.Frame.Compatibility.Thms
make check CHECK_TARGETS="+$r +$c +Silmaril.SSA.RunCong.Interface.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/FrameRuns.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiFrameRuns
lake env leanchecker --fresh "$r"
lake env leanchecker --fresh "$c"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/KrishnaswamiFrameRuns/Thread/PoolLeRFrameRuns/Thms.lean
[defs]: ../../../../Silmaril/SSA/KrishnaswamiFrameRuns/Thread/PoolLeRFrameRuns/Defs.lean
[root]: ../../../../Silmaril/SSA/KrishnaswamiFrameRuns/Thms.lean
[impl]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiFrameRuns/Thread/PoolLeRFrameRuns.lean
[bind]: run-cong-bind.md
[independent]: ../../../../Silmaril/SSA/RunCong/Frame/Thms.lean
[earlier]: run-cong-frame.md
[bridge]: ../../../../Silmaril/SSA/RunCong/Frame/Compatibility/Thms.lean
[interface]: run-cong-interface.md
[client]: ../../../../tests/ssa/krishnaswami/FrameRuns.lean
[delta]: ../delta-frame-runs.tsv
[names]: ../frame-runs-names.tsv
