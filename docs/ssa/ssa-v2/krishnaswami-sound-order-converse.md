# Standard SC soundness with the determinacy rule enabled

**On the standard heap, Krishnaswami’s semantic induction proves
soundness with the laws and the determinacy rule enabled.** Silmaril
supplies his tree converse (C). That leaves two guards in this induction.
An [independent proof for derived judgments](#if-all-rules-are-enabled)
needs neither guard.

## The two remaining guards

`R b k` says that flag `b` permits rule `k`. The functions below
are independent. Enabling one rule imposes no obligation for the other.

| Guard | Required result |
| --- | --- |
| `hU` for `R b .fixUnif` | `(poolEqRuns A).Unif`, the full change-of-feedback rule. The [name-preserving rule](comparisons/krishnaswami-fix-unif-runs.md) alone does not supply this premise. |
| `hRoT` for `R b .roInv` | `SSA.V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr A)) .tot`, the total-mode invariance property with the revised run effects. A partial-mode theorem does not supply it. |

For a rule set that keeps read-only strengthening in partial mode only,
see [progress and partial invariance on runs](comparisons/total-run-rules.md).
It removes the total invariance hypothesis and gives weaker premises for
deterministic choice, discard and the two fork movements.

## Author statements and Silmaril specializations

**Neel Krishnaswami** adds two theorems in *ssa-v2*,
`lean/SSA/SC/Std/SoundRunsOrderLaws.lean`, section `Conv`,
at `990f4482dfe327f5a27021e26ae4f34469b577f9`. See
`notes/concurrent/refinement.md` §4.15 and
`notes/concurrent/invariant-safety.md` §7.13 (C).
The [earlier assembly][earlier] at
`e04d168ec2635047a28e811ac3a9ae083c458cab` proves the laws. His
[choice rule](krishnaswami-det-order.md) supplies the determinacy
premise from (C). Silmaril applies its [standard proof of (C)](krishnaswami-det-conv.md)
to both theorems (17 December 2026).

The standard proof recovers a single deterministic base bound.
For Krishnaswami’s approach to (C) beyond the standard heap, see
[replay through a specified solo return](comparisons/deterministic-through.md)
for the base-tree case of §7.14.

Import the [supplement][api]. Names are in `SSA.V4b3f8f5b.SC.Std`.

| Conclusion | Krishnaswami, taking (C), `hU`, `hRoT` | Silmaril, taking `hU`, `hRoT` |
| --- | --- | --- |
| The derived judgment has the revised semantics `SSA.V4b3f8f5b.Ref.CJudg.SemOrder` | `CDerOn.soundOrder_std_laws_ofConv` | `CDerOn.soundOrder_std_ofUnif_ofRoInv` |
| An equation derived at either flag holds for equality of pools on runs | `CEq.sound_std_order_laws_ofConv` | `CEq.sound_std_order_ofUnif_ofRoInv` |

For the rule set excluding just `.fixUnif` and `.roInv`, use
`CDerOn.soundOrder_std_of_noFixUnif_of_noRoInv` or
`CEq.sound_std_order_of_noFixUnif_of_noRoInv`. Supply the two syntactic
exclusions and the derivation. No extra premise of endpoint validity
or model soundness is needed. This retains `.fixUnifN`, `.eqEffectReg`,
`.eqEffectLab`, `.law` and `.det`. Their own typing and equation
premises still apply. The exclusion of `.roInv` covers both modes.

All six results take the original derivation. The [client][client]
checks the conditional statement, supplies full uniformity separately
when read-only invariance is disabled, and derives soundness without
either extra premise for the rule set excluding just those two rules.
It constructs a `.det` derivation from the two typing derivations,
three effect-tag tests and a derived choice-absorption equation.

## If all rules are enabled

For a derivation `d` with the same standard specifications, effects
and heap axioms, [`SSA.RunEffects.Judgment.standard_semOrder d`][derived]
gives the single-witness meaning with **every rule enabled**.
Apply [`SSA.V4b3f8f5b.Ref.CJudg.SemOrder.of_single`][compat] to
get the revised meaning. This route exploits derivability and
does not give full uniformity for arbitrary semantic squares.

The total read-only premise quantifies over arbitrary semantic
typings. It is **false at natural-number names**. In [Krishnaswami’s
fork/join example (G1)][derived], the read-only effect transfers
to the revised predicate by `SSA.V4b3f8f5b.SC.CEffRegR.of_single`,
and the failed total triple is unchanged. At these names, satisfying
`hRoT` in the semantic induction therefore requires disabling
`.roInv` at both flags.

In the [allocate/read/free example](krishnaswami-shared-runs.md),
Krishnaswami proves the equation with `NoDetRo`, so both guards
are vacuous.

## Use the equation theorem

This example admits any subset of the other rules. For a concrete
rule set and a derivation using choice absorption, see the [client][client].

```lean
module
import Silmaril.SSA.KrishnaswamiClosedRuns.Std.SoundRunsOrderLaws.Thms

open SSA.Designated.Ref SSA.Designated.SC.Std

example {A : Type} [DecidableEq A] [Infinite A] {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (noU : ∀ b, ¬ R b .fixUnif) (noRo : ∀ b, ¬ R b .roInv)
    {b : Bool} {j : CEqJ (thr A)}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns A) :=
  SSA.V4b3f8f5b.SC.Std.CEq.sound_std_order_of_noFixUnif_of_noRoInv noU noRo h
```

## Reproduce the checks

```sh
m=Silmaril.SSA.KrishnaswamiClosedRuns.Std.SoundRunsOrderLaws.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/SoundOrderConv.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/DetConvAudit.lean Conc.DetOrder Std.DetOrder Std.SoundRunsOrderLaws
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

See the [author notice][notice] and [source names](sound-order-converse-names.tsv).
The SHA-256 of the whole author file, including the earlier statements, is
`0fea6bc1b643fb52d213cc90544db29bd9a9c577069831fc14d1ae928a769ab5`.
Only section `Conv` is new here.

[api]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Std/SoundRunsOrderLaws/Thms.lean
[earlier]: ../../../Silmaril/SSA/KrishnaswamiForkRuns/Std/SoundRunsOrderLaws/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/SoundOrderConv.lean
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
[derived]: comparisons/standard-semorder.md
[compat]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Compatibility/Thms.lean
