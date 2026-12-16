# Neel Krishnaswami’s λ_lab at refined types

Neel Krishnaswami developed both calculi, the rules and their soundness theory in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and notices](../../../NOTICES/KrishnaswamiSSA),
[coverage ledger](ssa-v2/concurrent.md) and
[corrections](ssa-v2/corrections.md). The results below are new extensions.
The [pinned development](../../../Silmaril/SSA/Krishnaswami) is unchanged.

The questions are in `notes/lab-assertions.md` §6.1, (S8), (S9), (S12),
`notes/lab-assertions-issues.md` issue 2, and
`notes/concurrent/theorems.md` §6.1. We compare the real syntax
`SSA.LTm` with its image under `LTm.emb` in `SSA.Ref.CTm`.
The inner calculus has the thread-law flag set to false. Terms can still
contain thread operations. The [public declarations](../../../Silmaril/SSA/Conservativity/Thms.lean)
are in `SSA.Conservativity`.

## S8 · Lifting equations to refined types

* `Annotated.leqv` and `Annotated.cder` interpret one calculation in both
  systems. Concrete λ_lab axioms and substitutions of equal values require
  partial typings at the leaves, with possibly different region effects.
  Transitivity uses the same intermediate term and refinement. Congruences
  carry the assertions at value binders, the type at a stoup binding, or
  the shared invariant in a loop. No premise supplies the target equation.
* `Conway.annotated` constructs the annotations automatically.
  `Conway.cder` lifts **every** λ_lab rule except `fix_unif` at unrestricted
  exits and input. The rule-set generator from `lean/SSA/Conc/MetaRules.lean`
  tracks the actual constructors of `LEqv`. Values can change in each
  congruence. The sole specification condition, `FreePre`, asks for an
  expressible ghost argument with a precondition admitting the empty state
  in every environment. A frame carries the rest. No condition is put on
  the postcondition or the region axioms. `type_reg` and `type_lab` derive
  intermediate typings using closed effect generators. Consequence permits
  any stronger input assertion on a region with these exits.
* `measured_uniformity` transports the second loop’s unfolding through an
  annotated commuting square. Stoup substitution is implemented by binding
  and two β steps. The first loop’s variant must be equivariant and
  well-founded, its existential closure must cover the trivial refinement,
  and the body must type with strictly smaller recursive calls. Then
  `CDer.fixUnique` identifies the solution. Purity of the comparison is
  unnecessary under these hypotheses.

This extends the one-step `LAx.cder_reg` and `LAx.cder_lab` of
`lean/SSA/Conc/Embed.lean`. A failed intermediate typing rules out a
particular replay. It does **not** refute the existence of a different
derivation between the endpoints. General lifting from endpoint typings alone
at restrictive exits, and arbitrary pure uniformity without a variant in
`CDer`, remain unsettled. No inclusion or conversion rule was added.

## S9 · Failure of conservativity

`Choice.nonconservative` answers the real-region question negatively for
the pinned rules. Compare two closed jumps, one carrying the result of a
pure instruction of type `1 → 1 + 1`, the other carrying the left injection.
The refined model interprets the instruction as left. Only `stoup`, `app`
and `rewrite` occur in the derivation. Both assertions are unrestricted.
There are no region axioms and the sole action, the scheduler, has a valid
`{emp} choice {emp}` specification. Neither program invokes it. The
effect algebra exists and the proof works for any such algebra.
`Choice.separate` uses the relational model with the instruction interpreted
as right. By `Interp.sound_lab` even the full λ_lab theory cannot equate
the two jumps. The difference comes from testing equality in **one** value
model. This example requires neither ghost code nor loop simulation.

`structural_reflects` gives a sufficient restriction on actual `CDerOn`
derivations. It excludes `rewrite`, `eqBot`, `eqEx`, `fixUnique` and `law`.
All typing rules and both thread flags are allowed. The proof interprets
extra nodes as a closed loop and commutes this interpretation through
renaming and both substitutions. Hence intermediate terms need not be real.
This auxiliary interpretation has no execution or erasure contract.
The separate annotated calculation supports syntactically justified value
rewrites. No minimality of the five exclusions is claimed.

The witness specializes Krishnaswami’s `lean/SSA/Std/{Model,Specs,Thr,Eff}.lean`
and uses `lean/SSA/{Model/Rel,Lab/Sound}.lean`.

## S12 · Erasure and derivable deletion

`erase_subst` and `erase_ren` transport **successful** erasure.
`Deletes` specifies local elimination of a functional observation with
an available witness, an unused fresh name, a matched inhale/exhale or a
fresh-name-prefixed matched pair. The last two require availability
(`Avail` or `AvailNu`) and determinate exhale. Observation needs a
weakened erased body, so its witness may still occur in ghost code.
`Removes` checks the two partial typings at each local step. Steps compose
and lift through the pin’s typed one-hole contexts when laws are closed
under substitution. `Removes.erasure` and `erasure_in_label` prove both
the computed erasure and a refined equation when the result is real.

`probe_iff` gives a necessary **and** sufficient condition for a matched
pair followed by an immediate return, with determinate exhale at unrestricted
input and exits in the standard inner calculus. The condition is availability
on every heap. `avail_of_teq` proves necessity even for an arbitrary body
after the first inhale. Agreement must match the immediate exit in the
inert environment, so the first step needs a compatible resource.
`probe_erase`, `probe_typed`, `done_typed`, `bot_determinate` and
`blocked_not_equal` exhibit the failure at the false assertion. Both
programs type and erasure succeeds, yet no inner equation relates them.

See `lean/SSA/Conc/{Rules,EqLaw,CtxTy,Embed}.lean` and
`lean/SSA/Std/EqTEqEff.lean`. The matched pair adds a resource and then
removes it. The reverse order can change the heap. The concurrent
`CLaw` has neither a general reverse cancellation nor a replacement
rule. The deletion criterion is sufficient in general, and exact only
for the stated probe. The pin’s partial erasure rejects thread nodes and
computational uses of a removed binder. It does not implement the later
variable separation proposed in `notes/lab-assertions-fork.md` §9.

## Check

```sh
lake build --wfail +Silmaril.SSA.Conservativity.Thms
make check CHECK_TARGETS='+Silmaril.SSA.Conservativity.Thms'
lake env leanchecker --fresh Silmaril.SSA.Conservativity.Thms
```
