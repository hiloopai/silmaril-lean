# Typed equality from an abstract SC run relation

**[Neel Krishnaswami][notice]** derives rules for regions and labels from
any `E : SSA.SC.EqSemRuns T`. The rules keep a specified exit stoup
and validity on runs for both endpoints. They work independently of
the [concrete pool instance](run-cong-interface.md).
The [judgment rules](krishnaswami-judg-runs.md) extend these equations
to actions, threads and locks, and describe when they transport effects.

Import [`Silmaril.SSA.RunCong.EqSemRunsRules.Thms`][thms] and open
`SSA.SC` or `SSA.Designated.SC`. The [definitions][defs] distinguish four predicates.

| Predicate | Meaning |
| --- | --- |
| `ValidAtRuns L γ D c q` | Run validity of the tree at part `q.1` for the return post of `L` and observation `q.2`. The principal stop post is empty. |
| `RelAtRuns E L γ D c c' q` | The corresponding tree relation with the returned part's names included in the post. |
| `CEqRegRuns E L r r' P` | At every environment and admitted part of `P`, relate the two region denotations. Reserve the names of the environment and the part. |
| `CEqLabRuns E L t t' M` | At each incoming value and admitted part of `M`, also reserve the names of the incoming value. |

## Choose a rule

* `EqSemRuns.post` changes the post by binding a return. For each
  larger reservation the old post must imply the new one and bound
  the support of the returned part. `bindN` passes the names of the
  result and the part to the continuation.
* `RelAtRuns` provides `validAt`, `symm`, `trans`, `post`, `refl`,
  `bind`, `forget`, `narrow` and `frame`. The input and output
  reservations are explicit.
* At either typed judgment, `h.left` and `h.right` give partial
  validity. Use `symm` and `trans` to compose comparisons. Under W1,
  `refl` takes validity and `of_eq` takes validity and equal
  denotations. `frame` extends the stoup and the precondition.
* The region rules include `conseq`, `narrow`, `or`, `bot`, `ex`,
  `app`, `let_`, `letpair`, `case` and `slet`. The label rules
  include `sub`, `narrow`, `fst`, `snd`, `pair`, `lam` and `slet`.
* `CEqLabRuns.fix` compares both the exit label and the feedback
  body. `fixUnique` additionally uses W1, an equivariant well-founded
  variant relation, validity of the exit and decreasing body, and a
  solution of the unfolding equation. Its conclusion is equality
  with the loop at the existentially quantified variant.
* `CEqRegRuns.seqT` compares continuations after a common run-valid
  family of trees. The prefix may return a ghost variable. `seq`
  specializes to a region prefix and `seqU` to a unit result.
  `SSA.Ref.validRegRuns_retVar`, `validAtRuns_ret` and
  `validRegRuns_retUnit` give the corresponding return triples.

## Use the earlier interface

The local bridges `CEqRegRuns.iff_reg E L r r' P` and
`CEqLabRuns.iff_lab E L t t' M` are proved by `Iff.rfl`.
The respective right sides are `E.Reg L r r' P` and `E.Lab L t t' M`.
In the pool interpretation these reduce to `PoolRelRuns.Reg` and
`PoolRelRuns.Lab`, so the existing directional rules apply directly.
An arbitrary `E` need not entail a pool comparison.
For example, the [choice characterization](run-cong-choice.md)
uses the concrete five-observation order to compare the two branches
at the specified exit stoup.

These are rules about denotations. They leave the historical
`soundIn` over `EqSem` unchanged. They do not turn partial validity
into threadwise safety, termination, effect typing, or a derivation
in the calculus.

## Source and verification

Krishnaswami wrote the four definitions, fifty theorems, [proofs][proof]
and source comments in *ssa-v2*, `lean/SSA/SC/Conc/EqSemRunsRules.lean`
at `dd6c851bb38845ae472ca052188a7c475d60ca92`,
Git blob `e50a686f9695cf4926842eedba2bead711f889b7`. The source note
is `notes/concurrent/refinement.md` §4.15. Silmaril split the file
into headers and proofs on 2026-12-17, used the historical
`S.BaseDes` and `supp_of_supports_ret` spellings, and supplied the two
bridges, designated exports and tests.

The [client][client] applies abstraction followed by a jump, changes
a feedback loop, frames a region and specializes both judgments.
The [audit][audit] checks the owners and designated exports of all
54 source names, the bridges, the absence of a concrete instance
dependency and the transitive axioms through opaque proofs.

```sh
m=Silmaril.SSA.RunCong.EqSemRunsRules.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunCong.Interface.EqPoolRuns.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/eqsem-runs-rules/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/eqsem-runs-rules/Audit.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/RunCong/EqSemRunsRules/Defs.lean
[thms]: ../../../../Silmaril/SSA/RunCong/EqSemRunsRules/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunCong/EqSemRunsRules/Rules.lean
[client]: ../../../../tests/ssa/eqsem-runs-rules/Client.lean
[audit]: ../../../../tests/ssa/eqsem-runs-rules/Audit.lean
