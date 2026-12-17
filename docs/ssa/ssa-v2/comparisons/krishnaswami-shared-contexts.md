# Contextual equality for the heap example without an invariant premise

Allocating a cell holding seven, reading it, freeing it and returning
the value is contextually equal to returning seven directly.
[Neel Krishnaswami][credit] proves this in the standard sequentially
consistent model. His new derivation needs none of the three rules
that require separate soundness checks.

## Which theorem to use

Import [`Silmaril.SSA.KrishnaswamiSharedContexts.Thms`][api].
For an arbitrary **derived** region equation at either flag, use
`SSA.StandardClosedRuns.CEq.ctxEqR_std_order_laws d`. For the heap
example, use `SSA.StandardClosedRuns.prog3_ctxEqR_order_laws`.

The table gives the arguments under each namespace in `SSA`.
All three rows use exactly the same `V4b3f8f5b.SC.Pool.Fill.CtxEqRuns`.

| Namespace | `CEq.ctxEqR_std_order_laws` | `prog3_ctxEqR_order_laws` |
| --- | --- | --- |
| [`V4b3f8f5b.SC.Std`](krishnaswami-closed-order.md) | `hDet hU hRoT d` | Total read-only invariance |
| [`V014e1d3a.SC.Std`][author] | Same three checks and `d` | No premise |
| [`StandardClosedRuns`][api] | `d` alone, by Silmaril’s `region` | Export of Krishnaswami’s new proof |

The [author header][author] also exports `CEq.ctxEqR_std_order` and
`prog3_ctxEqR_order` unchanged. It can be used without importing
Silmaril’s derivation-only theorem.

## Why the premises differ

Krishnaswami applies the general theorem to
[`prog3_eq_noRo false`](../krishnaswami-shared-runs.md).
At **both flags**, `CRuleD16.NoDetRo` excludes `det`, `fixUnif` and
`roInv`. Each check is an implication from permission to use that
rule. The original `NoDet` permits `roInv`, so its application
requires total read-only invariance. That premise fails even in a
model where the heap equation holds.

```lean
module
import Silmaril.SSA.KrishnaswamiSharedContexts.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std

example :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model ℕ).Mt (thr ℕ).sem
      (regTy lty7 (Designated.Ref.obsA (thr ℕ) [] ⊤ ∅)) ∅ (regFill prog3) (regFill exit7) ∧
    ¬ V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr ℕ)) .tot :=
  ⟨V014e1d3a.SC.Std.prog3_ctxEqR_order_laws, StandardClosedRuns.not_total_roInv⟩
```

Silmaril’s [proof for arbitrary derivations](standard-closed-runs.md)
works even when all rules are enabled. It does not prove the three
semantic conditions on arbitrary inputs. Call `StandardClosedRuns.observe`
with either contextual theorem, a closing test typed on runs and a
compatible heap frame. Both programs are fault-free and agree on
nominal exits, possible divergence and possible deadlock. This gives
no general termination guarantee or comparison with release-acquire
execution.

## Source and checks

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §4.15
(rows 6–7), `lean/SSA/SC/Std/EqPoolHolesRuns.lean`, (T3).
The file at `159258dd064e7c4fbffc2023d795a84327b6c3e7` is identical
at `014e1d3abdbd796da37553646f2c993516745ff8`.
See the [SHA-256 file table](../delta-shared-runs.tsv).

Silmaril adapted the imports and names on 17 December 2026.
Three author declarations keep their previous owners.
The [client][client] checks both signatures, both flags and ownership.
It witnesses the precondition and derives a native separation contract
for the pair of programs with every rule enabled.

```sh
m=Silmaril.SSA.KrishnaswamiSharedContexts.Thms
t=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$m +Silmaril.SSA.StandardClosedRuns.Institution.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/SharedContexts.lean"
lake env leanchecker --fresh "$m"
lake env lean --run "$t/ClosureAudit.lean" 1 KrishnaswamiSharedContexts
node "$t/check_docs.cjs"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
[author]: ../../../../Silmaril/SSA/KrishnaswamiSharedContexts/Std/EqPoolHolesRuns/Thms.lean
[api]: ../../../../Silmaril/SSA/KrishnaswamiSharedContexts/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/SharedContexts.lean
