# From a total witness at each state to a scheduler guarantee

[**Neel Krishnaswami**][notice] proves the pointwise total-closure laws
in *ssa-v2*, `notes/concurrent/total-runs.md` §§9 and 10.7,
at `1d6c8bd434038c55485d537832a945dc6a7d673c`. This release ports
all **13** new theorems with their original names and hypotheses.
Silmaril supplies the module split, [clients][client] and [checks][audit].

**To prove a closed program total**, start with a standard total
typing of a convenient region, use an equation on runs to transfer
pointwise validity to your region, then apply the scheduler theorem.
You don't need a total typing of the region you run.

## Which witness can vary?

Krishnaswami's [two total closures](krishnaswami-total-closures.md)
share the order on runs. The laws here concern the pointwise one.

At a thread part `p`, ceiling `m` and lockset `O`,
`SSA.SC.Pool.TotBelow` (T↓) asks for a larger reservation
`D₁ ⊇ D` and a tree `w`. At `p` and `D₁` the given tree is
below `w` in `LeRet`, and `w` is threadwise totally safe for
the specified return post and the empty stop post.

At a calculus holding `q`, `SSA.Ref.scTotBelow` also requires
validity on runs at the original `D`. **One witness and reservation
serve all ceilings and locksets allowed by that holding.** They may
vary with the holding, the initial reservation and the environment.
R3 applies [the earlier closed transfer theorem](krishnaswami-total-runs.md)
to each singleton precondition, then combines the framed triples.
The proof needs no single tree that works for the whole precondition.

## Choosing the theorem

| Input | Public theorem and conclusion |
| --- | --- |
| [R3 · Tree][pool] | `SSA.SC.Pool.TotBelow.run_tripleTotal` takes T↓ at `(h, emp)`, ceiling `⊤`, empty lockset, for `retPost True 𝒬` at each `h ∈ Pre`. The reservation covers `supp h`. The resulting scheduler post is `Machine.plus 𝒬`. |
| [R4 · Strictness][pool] | `SSA.SC.Pool.totBelow_ar2` puts [X4's two-lock tree](comparisons/krishnaswami-pool-levels.md) in T↓ for the universal return post at **every** ceiling and lockset. Threadwise total safety fails for **all** return and stop posts, reservations, ceilings and locksets. |
| [R5 · Laws][conc] | `SSA.Ref.scTotBelow_knMono`, `scTotBelow_ret`, `scTotBelow_cons`, `scTotBelow_frame`, `scTotBelow_forget`. The first enlarges the set of names known to cover the part. Frame requires W1. Forget requires equivariance, W1 and a smaller reservation still supporting the tree, post and owned part. |
| [Threadwise validity][conc] | `SSA.Ref.scTot_validReg_below` and `scTot_validLab_below` use the typed tree as its own witness. For a label, the reservation also covers the label argument. |
| [R7 · Equation][conc] | `SSA.SC.CEqRegRuns.totBelow` transports validity **from right to left** at the same entry assertion. The equation can use a different stoup type (specification of the exits). Supply equivariance, no invention, W1 and local actions. |
| [R8 · Closed region][conc] | `SSA.Ref.scTotBelow_run_tripleTotal` takes a return stoup with post `obs(⊤, ∅) ∗ Q`. Every initial world with empty tokens and that observation must satisfy the entry assertion. The scheduler post is `Machine.plus (exitPostT Q)`. |
| [R9 · Standard derivation][std] | `SSA.SC.Std.CDerOn.sound_std_totBelow` and `sound_std_totBelow_lab` project safety from standard soundness for a total region or label typing, then use the inclusion above. |

R3 and R8 require inhabited formulas, equivariance, no invention,
W1 (supports take unions under joins) and I0 (a defined action has
a response). In R3, `retPost True 𝒬` requires an empty lockset at
return as well as membership in `𝒬`. R3 asks for finite support of
`𝒬`. R8 derives it from the closed assertion. For every compatible frame
the scheduler cannot fault, diverge or block. Each nominal return
preserves the frame and satisfies the projected post. `plus` asks
for a satisfying part of the final owned world.

R4 assumes W1, persistent actions, equivariance of both machine
and invariant semantics, and no invention. The two distinct locks
are known, fully owned and free. Their invariants each describe
exactly the empty part. The reservation supports the return tree.
If the second level is at least the first, the two acquisitions
violate the strict decrease required by threadwise safety. The
return tree still witnesses T↓. This example is at a part with
lock cells. R3 starts with **empty** tokens.

## Use the public API

```lean
module
import Silmaril.SSA.KrishnaswamiTotalRoutine.Thms

open SSA SSA.Designated.SC.Std

example : (SSA.Ref.scTotBelow (thr ℕ)).Frame :=
  SSA.Ref.scTotBelow_frame Heap.w1
```

In the [named clients][client], `SSA.TotalRoutineClient.allocation`
uses R9 on `exit 7` and R7 on Krishnaswami's allocation, read and
free equation at either flag. The grade of the return stoup may
differ from the equation's grade. This proves safety and makes
no effect claim. `returnsSeven` applies R8 from the
empty owned heap. `stoup` exercises the label theorem and
`equalLevels` constructs distinct locks of level zero for R4.

R9 uses [decision 74's rules](comparisons/krishnaswami-partial-ro.md),
`SSA.V60339516.Ref.CDerOn`, with the
[`SSA.Vff77e904.SC.Std.eff` algebra](krishnaswami-step2.md).
Read-only invariance in these rules is partial only. The semantic premise is
`∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif`. The clients exclude
that rule. R9 proves neither unrestricted uniformity nor closure
of T↓ under all the rules. For a later SC calculus in which false
equations can use this rule without a pool-uniformity premise, see
[loop uniformity for false-flag equations](krishnaswami-unif-false.md).

## Source changes and limits

The [file table](delta-total-routine.tsv) gives SHA-256 hashes for
all eight changed paths since `60339516e2b6f1faa0aac140207081adfca4c53e`.
The [declaration table](total-routine-names.tsv) gives the source and
public owner of each theorem. No existing Lean declaration changed.

- `12242df180af321273d204bbcc9244e76ee25613` revises §10.2's
  disjunction example to use a common post, adds a held-lock
  variant and explains why acquisition must handle both possible
  invariant parts. In §10.4's hereditary-closure argument, replace
  threads justified by refinement **before** stepping. The proposed
  invariant tracks held levels, and the inner induction is on run
  length. These are arguments on paper.
- `a5d71297f47adab8a8c06f7b3b6f2d2f84a08db4` links X5 from
  `notes/concurrent/README.md` and `lean.md`. Neither intermediate
  revision changes Lean.
- `1d6c8bd4` adds the three Lean files, their SC imports and layout
  counts. §§9 and 10.7 record the proofs. The list numbers R3, R4,
  R5, R7, R8 and R9 and includes the two unnumbered validity lemmas.
  There is no separate R6 in this list.

At this pin X5 remains an argument on paper. The standard-model
questions about pointwise acquisition and sequencing remain open
in the note. The hereditary relation T⇓ (`TotCl`) has separate
[laws and typing corollaries](krishnaswami-hereditary-laws.md)
and a proposed scheduler theorem. R3 and R8 establish the
scheduler result for T↓ only. See [current coverage](current.md)
for work beyond this increment.

## Comparison with the author’s Lean

All 13 elaborated types matched across Lean 4.34.0 and the
Silmaril toolchain after translating 48 dependency names. The
comparison retained universes, binder names and kinds, argument
order and bound-variable indices. It ignored expression metadata
and macro scopes on binder names. It compared statements only.
The public proofs are checked by kernel replay.

In particular, `SSA.Machine.SafeDTotRev` is the source's
`SafeDTot`. The calculus uses `SSA.Designated`, `Sig.BaseDes`
and `SSA.Std.sigD16`. Its rule names are `SSA.Ref.CRuleD16`.
R9 refers to the versioned derivations and effects above.
The three new source modules passed with warnings treated as
errors. Eight unchanged dependencies emitted warnings in the
original Lean 4.34.0 build.

## Reproduce

```sh
m=Silmaril.SSA.KrishnaswamiTotalRoutine.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/TotalRoutine.lean
lake env lean --run tests/ssa/krishnaswami/TotalRoutineAudit.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 3 KrishnaswamiTotalRoutine
lake env leanchecker --fresh "$m"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[pool]: ../../../Silmaril/SSA/KrishnaswamiTotalRoutine/Thread/PoolTotBelowLaws/Thms.lean
[conc]: ../../../Silmaril/SSA/KrishnaswamiTotalRoutine/Conc/TotBelowLaws/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiTotalRoutine/Std/TotBelow/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/TotalRoutine.lean
[audit]: ../../../tests/ssa/krishnaswami/TotalRoutineAudit.lean
