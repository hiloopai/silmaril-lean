# Soundness of derived SC heap judgments and the limit of total invariance

Every derivation in [the revised standard heap calculus][rules] has
[Neel Krishnaswami’s][credit] meaning `CJudg.SemOrder` at the SC
pool model. **All rules may be enabled.** Yet his semantic premise
`(scTot T).RoInvAtR .tot` is false on the standard heap with
natural-number names.

These statements have different quantifiers. The first concerns
**derivable** premises. The second tests **every** term with a
total triple and a read-only effect on runs. The fork/join in
[invariant safety §7.3 (G1)][example] has both semantic properties.
At the specified wide post its read-only total typing cannot be
derived in the frozen calculus.

## Connecting the statements

Krishnaswami's *ssa-v2*, `notes/concurrent/refinement.md` §4.15
and `SC/Conc/SoundRunsOrder` at
`91606423ed9193770e48350c67aa21fd6071f21c`, give an induction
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
| `Judgment.standard_semOrder`, `standard_semOrder_all`, `standard_holdsRuns` | [Standard soundness][sound] gives the author's conclusions at any infinite type of names with decidable equality. No rule-specific premises are needed. |
| `TotalInvariant.not_roInvAtR`, `not_threadwise_roInvAtR` | (G1) refutes the exact total premise and its analogue for historical threadwise partial safety. |
| `TotalInvariant.roInv_condition_iff` | At names `ℕ`, the printed total premise `hRoT` holds exactly when `R` excludes `roInv` at both flags. Krishnaswami's partial rule `scRuns_roInvAtR` holds on runs. |

The standard derivation proof uses the original restriction to inner
equations at `eqEffect`, the segment interpretation of typings, and
the one-way bridge to effects on runs. It does not establish the six
semantic premises. In particular, `SatOrder` in Krishnaswami's
later `SC/Conc/EqPoolRunsLaw` at
`f281fc066d110c8c54fb4b2c59e3a0c286c5f365` quantifies over law
instances with **semantic** `ValidOrder` premises. The result here
does not imply that satisfaction statement or soundness of a
calculus allowing unrestricted outer transfer and total invariance
together. It makes no claim about RA.

## Closed observations after substitution

Krishnaswami's §4.15 switch checklist at
`d123d8975afe16f1569ddb46144919532a5fb68c` asks for contextual
equality with the **program itself typed on runs**. Use
`Judgment.semOrder_context` on the region equation. It composes
[row 6][holes] with [row 7][closed]. The two fillings have the
required run typings. At any token-free initial part and compatible
world frame, the scheduler observations `out⁺` agree and neither
execution can fault. This uses I0 and the four model conditions of
`semOrder_iff`. The program belongs to `Pool.HoledRuns` with an
empty principal stop post. Its result type and return post are
arbitrary. No additional bounds on the names of the frame are needed.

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

The [client][client] also checks the outer equation of (G1), its substitution into
any such program, the partial invariant rule, and the failure of the converse from meaning
to derivability.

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
