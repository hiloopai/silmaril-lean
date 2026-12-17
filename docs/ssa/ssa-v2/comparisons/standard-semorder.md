# Soundness of derived SC heap judgments and the limit of total invariance

Every derivation in [the revised standard heap calculus][rules] has
[Neel Krishnaswami’s][credit] meaning `CJudg.SemOrder` at the SC
pool model. **All rules may be enabled.** Yet his semantic premise
`(scTot T).RoInvAtR .tot` is false on the standard heap with
natural-number names. In fact **every typing step** preserves arbitrary
semantic premises if total invariance is guarded.

These statements have different quantifiers. The first concerns
**derivable** premises. The second tests **every** term with a
total triple and a read-only effect on runs. The fork/join in
[invariant safety §7.3 (G1)][example] has both semantic properties.
At the specified wide post its read-only total typing cannot be
derived in the frozen calculus. Admitting outer transfer there
makes the original total invariant rule unsound.

## Connecting the statements

Krishnaswami's *ssa-v2*, `notes/concurrent/refinement.md` §4.15
and `SC/Conc/SoundRunsOrder` at
`91606423ed9193770e48350c67aa21fd6071f21c` give an [induction][port]
parametric in the semantic relations. At the standard heap his
[`CDerOn.soundOrder_std`][author] has six premises. Two concern
determinacy through sequencing and feedback. Four concern the
enabled rules for laws, deterministic choice, uniformity and
total invariance.

Silmaril's [corollaries][api] of 17 December 2026 use the same
`RunOrder.Ref.CDerOn`, operation specifications, effect algebra
and heap axioms as that theorem.

| Result | Scope |
| --- | --- |
| `Judgment.semOrder_iff` | On any SC model satisfying equivariance, no invention, W1 and locality, `Meaning j` is equivalent to `j.SemOrder` with the pool equality at both flags. The equation cases are definitionally equal. |
| `Judgment.of_inOrder` | At an equation it suffices that the equality at **that flag** implies run refinement. Symmetry supplies the converse direction. No such test is needed at typings. |
| `Judgment.extended_semOrder` | The [checked extension][checked] also has the author's meaning, in any SC model satisfying the stated machine and specification assumptions. |
| `Judgment.standard_semOrder`, `standard_semOrder_all`, `standard_holdsRuns` | [Standard soundness][sound] gives the author's conclusions at any infinite type of names with decidable equality. No rule-specific premises are needed. |
| `Judgment.semOrder_reg_iff`, `semOrder_lab_iff` | At either flag a semantic equation preserves every semantic partial typing, including at a different output stoup. The input remains fixed. |
| `TotalInvariant.not_roInvAtR`, `not_threadwise_roInvAtR` | (G1) refutes the exact total premise and its analogue for historical threadwise partial safety. |
| `TotalInvariant.roInv_condition_iff` | At names `ℕ`, the printed total premise `hRoT` holds exactly when `R` excludes `roInv` at both flags. Krishnaswami's partial rule `scRuns_roInvAtR` holds on runs. |

## Exactly which typing steps preserve semantic truth?

`Judgment.standard_typing_step` allows **all** partial steps and
all total steps with the [invariant test][checked]. It uses the
independent standard heap proofs of [deterministic sequencing][seq]
and [feedback][loop] to discharge every composition test. Equation
premises are assumed true. The output must be a typing.

If permission depends only on a flag and rule name, the original
`roInv` enables both modes together. At names `ℕ`,
`TotalInvariant.typing_steps_iff` proves a necessary and sufficient
condition for **all enabled typing steps** to preserve semantic
truth. It is `¬ R false .roInv`, because typings have flag `false`.
The author's premise `hRoT` above additionally tests `R true`.

### Why the two unrestricted rules cannot coexist

`TotalInvariant.unsound_extension` applies to **any** relation on
judgments that contains the published standard derivations. Grant
outer total effect transfer just at the precondition and postcondition
of (G1), and close the relation under the original `CStep.roInv`.
The theorem produces a judgment in that relation **and** a proof
that its `SemOrder` is false.

Transfer keeps the receiver’s total triple and imports read-only
from the serial donor. Total invariance would then demand the
zero cell even at a join where the declared child post admits one.
The contradiction uses the empty frame and a lockset-free
invariant. [Checked rules][checked] permit this transfer and keep
the partial invariant rule. In total mode they test preservation on
the first segment. `not_restores` confirms that test rejects (G1).
See Krishnaswami’s alternatives in
`notes/concurrent/invariant-safety.md` §7.12(6–7) at
`26b65f27bbb41acd9277548fd81c824699bcaaa2`.

The standard derivation proof uses the original restriction to inner
equations at `eqEffect`, the segment interpretation of typings, and
the one-way bridge to effects on runs. It does not establish the
six semantic premises. `SatOrder` asks about all law instances
with semantic premises. The derivation result does not imply that statement. In
particular it does not use the proposed discard law on arbitrary
trees, whose hypotheses Krishnaswami revised in
`SC/Conc/EqPoolRunsLaw` at `09a15d4ccecb905ab16935211bb858940ddeeda6`.
These results concern SC.

## Closed observations after substitution

Krishnaswami's refinement §4.15, “Rows 6 and 7” at
`153324c3c2e422a8ec4db99276edf78bd1c7926d`, asks for contextual
equality when **the program itself is typed on runs**. The
[context relation][ctx] `SSA.RunContexts.CtxEq` keeps both filling
typings. Its tests quantify over `Pool.HoledRuns` programs with an
empty principal stop post. At a token-free initial part in any
compatible frame, the scheduler observations `out⁺` agree and
neither side can fault. The result type and return post are arbitrary.

- Use the existing `RunContexts.regionEq` on a semantic region
  equation. `Judgment.Label.semOrder_context` proves the label
  counterpart, allowing a different incoming value at each call.
  The model hypotheses are those of `semOrder_iff` plus I0, which
  excludes an empty success set for base actions.
- `Judgment.ctxEq_std_order` takes a standard derivation at either
  flag. `prog3_ctxEq_order` applies it to Krishnaswami’s
  [allocate, read, free example][alloc] and a direct exit with seven.

The fillings require no reserved names. [Substitution][holes] and
[closed adequacy][closed] impose no support bound on the owned
world or frame. For renaming the known names, trees and owned
part together, see [Krishnaswami’s permutation theorem](krishnaswami-perm-runs.md).

The [earlier context relation][old] asks for
`Fill.HasRev` and `HoledRev`. These proofs use `Fill.HasRuns` and
`HoledRuns` throughout. No completeness result about the observations
or the grammar is implied.

## Public client

```lean
module
import Silmaril.SSA.RunEffectOrder.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC.Std
open SSA.RunEffects.Judgment SSA.RunEffects.TotalInvariant

example : (∀ j, Der j → j.SemOrder (fun _ => poolEqRuns ℕ)) ∧
    ¬ (scTot T).RoInvAtR .tot :=
  ⟨fun _ d => standard_semOrder d, not_roInvAtR⟩
```

The [client][client] invokes the allocation example with no owned
names and an arbitrary surrounding heap. It also substitutes the
outer equation of (G1) and a label projection into typed programs,
checks the partial invariant rule and refutes closure of semantic
truth under the unrestricted invariant step. It checks the owners of
the calculus, semantic predicates and contextual relation, and the
references in the theorem statements.

```sh
lake build --wfail +Silmaril.SSA.RunEffectOrder.Thms
lake env lean -DwarningAsError=true tests/ssa/run-effects/Order.lean
lake env leanchecker --fresh Silmaril.SSA.RunEffectOrder.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunEffectOrder
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../krishnaswami-run-order.md
[author]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/Std/SoundRunsOrder/Thms.lean
[api]: ../../../../Silmaril/SSA/RunEffectOrder/Thms.lean
[client]: ../../../../tests/ssa/run-effects/Order.lean
[sound]: run-effect-sound.md
[example]: total-invariant-on-runs.md
[holes]: ../../../../Silmaril/SSA/RunCong/Holed/Thms.lean
[closed]: ../../../../Silmaril/SSA/RunCong/Closed/Thms.lean
[port]: krishnaswami-sound-runs.md
[ctx]: run-contexts.md
[alloc]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/EqExample/Thms.lean
[old]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolAdequacyR/Defs.lean
[checked]: run-effect-rules.md
[seq]: ../deterministic-sequencing.md
[loop]: ../deterministic-loops.md
