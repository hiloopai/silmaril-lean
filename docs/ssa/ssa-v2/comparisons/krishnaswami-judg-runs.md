# SC judgments and congruence on valid runs

**[Neel Krishnaswami][notice]** extends the [abstract equality on runs](eqsem-runs-rules.md)
to concurrent nodes, the safety of judgments and satisfaction of laws.
Import [`Silmaril.SSA.KrishnaswamiJudgRuns.Thms`][api] or an individual
`Silmaril.SSA.KrishnaswamiJudgRuns.Conc.<topic>.Thms` header.
The source names live in `SSA.Ref` and `SSA.SC`. The headers also
export them under `SSA.Designated.Ref` and `SSA.Designated.SC`.

## Choose the safety and effect clauses

[JudgSemRuns][judg] defines `CJudg.SafeRuns` for the designated judgment.
Partial region and label typings use `scRuns T`. Total typings retain
the total triple. Both sides of an equation must be valid on runs.
`j.ValidRuns Es` conjoins `j.SafeRuns` with the existing segment
clause `j.Eff Es`. An equation has a trivial effect clause.
Validity alone does not assert equality of the two denotations.

* `h.safeRuns` and `h.validRuns` carry SC safety and validity to
  their run readings. They do not recover threadwise safety.
* `CJudg.safeIn_scRuns hE hI hW1 hL hSg j` identifies
  `SSA.Specified.Ref.CJudg.SafeIn` at `SSA.Specified.Ref.scRunsSafety`
  with `j.SafeRuns`. The moded safety relation uses `Sg.lift`.
* [EqLawSatRuns][sat] uses `SSA.RunOrder.Ref.CLaw`, the law family
  of `SSA.RunOrder.Ref.CDerOn`. Apply `h : E.Sat Es 𝓔 Ax b` to a
  law with premises read by `CJudg.ValidRuns Es` and run-valid
  endpoints to obtain `CEqRegRuns E L r r' P`. `Sat.mono` restricts
  satisfaction from all laws to the non-thread laws.

## Use a region equation

[EqCongRuns][cong] provides `CEqRegRuns.op`, `opFresh`, `observe`,
`join`, `detach`, `newlock`, `acquire`, `release`, `destroy` and
`fork`. All ten take `hE hW1 hI hL` in that order. They use
equivariance, the world support law W1, no invention of names and
local actions. Each rule retains its own side conditions.
For example, `join` lifts equality of continuations under the joined
assertion and frame to equality under the handle and frame. For
`fork`, precision determines the split, and the child and parent
equations use their respective types.

[EqEffRuns][eff] transports segment effects from right to left.
`CEffReg.of_eq_at_runs hW1 hk heq heff` needs
`hk : ∀ π, δ.has π → E.KeepsEffAt Es π`. With `E.KeepsEff Es`,
use `CEffReg.of_eq_runs` or `CEffLab.of_eq_runs`. The predicate
`KeepsEffAt` quantifies over a smaller effect postcondition inside the
equality postcondition, with support of the part and both trees.
The transport premise remains explicit. These are the segment clauses
of (T4). The order-based effect judgments of §7 are separate.

## The validity-only instance

[EqSafeRuns][safe] constructs `V := EqSemRuns.ofValid T hE hI hW1 hL`.
Its relation is exactly the conjunction of the two validity triples.
Any run equality implies this relation by safety and symmetry.
`ofValid_sat`, `ofValid_detSound` and `ofValid_unif` establish
law satisfaction, the determinacy rule and unrestricted uniformity
for `V`. The uniformity proof splits on `Pool.HasStart` internally.
Without a start it uses support of the loop and vacuous validity.
See the [uniformity interface](krishnaswami-fix-unif-runs.md).

These proofs supply no `KeepsEff` premise and make no corresponding
claim about [pool equality](run-cong-interface.md). The client
specializes `join` to pool equality without using the coarse instance.
For the separate `SatOrder` predicate and its explicit hypotheses, see
the [pool law assembly](krishnaswami-pool-runs-law.md).

## Source and checks

Krishnaswami wrote the declarations and proofs in [ssa-v2 at
49fd2e6a][source], `lean/SSA/SC/Conc`, for
[`notes/concurrent/refinement.md` §4.15][note].
Silmaril split the headers and longer proofs on 2026-12-17,
qualified the historical calculus names, used `S.BaseDes` and
`Machine.PiSafeRev` for the corresponding source definitions, and
added the exports, [client][client] and [audit][audit].
The bind, iteration and forget proofs of `ofValid` are factored
into [internal lemmas][fields]. Earlier releases keep their pins.

| Source file | Declarations | Git blob |
| --- | ---: | --- |
| `JudgSemRuns.lean` | 5 | `43268cd36b1221f671b5b787763d961aaba253f3` |
| `EqCongRuns.lean` | 10 | `34d8ac24385c748ae8040a58a6916db74e5657a4` |
| `EqEffRuns.lean` | 8 | `64fd1b62a39119f0be295d54055b27105a975465` |
| `EqLawSatRuns.lean` | 2 | `57fdb12c26b0ba819df84477bda3a6d422a309c9` |
| `EqSafeRuns.lean` | 4 | `7cf7b059be6224d230192fa1aeeb93a5d9f3db64` |

```sh
m=Silmaril.SSA.KrishnaswamiJudgRuns.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami-judg-runs/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami-judg-runs/Audit.lean
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 5 KrishnaswamiJudgRuns
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[source]: https://github.com/neel-krishnaswami/ssa-v2/tree/49fd2e6a887431e970d0ac7d1bf321a7ff42da72/lean/SSA/SC/Conc
[note]: https://github.com/neel-krishnaswami/ssa-v2/blob/49fd2e6a887431e970d0ac7d1bf321a7ff42da72/notes/concurrent/refinement.md
[api]: ../../../../Silmaril/SSA/KrishnaswamiJudgRuns/Thms.lean
[judg]: ../../../../Silmaril/SSA/KrishnaswamiJudgRuns/Conc/JudgSemRuns/Defs.lean
[sat]: ../../../../Silmaril/SSA/KrishnaswamiJudgRuns/Conc/EqLawSatRuns/Defs.lean
[cong]: ../../../../Silmaril/SSA/KrishnaswamiJudgRuns/Conc/EqCongRuns/Thms.lean
[eff]: ../../../../Silmaril/SSA/KrishnaswamiJudgRuns/Conc/EqEffRuns/Thms.lean
[safe]: ../../../../Silmaril/SSA/KrishnaswamiJudgRuns/Conc/EqSafeRuns/Thms.lean
[fields]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiJudgRuns/Conc/ValidLaws.lean
[client]: ../../../../tests/ssa/krishnaswami-judg-runs/Client.lean
[audit]: ../../../../tests/ssa/krishnaswami-judg-runs/Audit.lean
