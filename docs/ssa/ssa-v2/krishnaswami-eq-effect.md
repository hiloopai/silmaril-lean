# Choosing the equality premise of an effect transfer

**Neel Krishnaswami** designed the calculus and proved these results in
*ssa-v2*. See the [author notice](../../../NOTICES/KrishnaswamiSSA/README.md),
the [SSA guide](README.md), and the preceding
[whole-lock switch](krishnaswami-step2.md). The versioned headers, compiler
comparisons and clients are Silmaril adaptations.

Import [`Silmaril.SSA.KrishnaswamiEqEffect.Thms`][api] for both
revisions in `SSA.Va743ddf4`. The two source changes are checked separately.

| Author revision | Scope |
| --- | --- |
| `a743ddf418004dd17b504a146be59e99a84b64d5` | [70 changed Lean files](delta-eq-effect.tsv) |
| `48b69ab84aa82be441c36f6c24e1a5456d05460a` | [Two revised closed results](delta-no-unif-ends.tsv) |

Each inventory gives the author file path, SHA-256 of its original bytes and
public theorem header. The first revision follows
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. The rule is described in
`notes/concurrent/syntax.md` §3.9 at the first pin. The second revision
updates [`lean/SSA/SC/Std/ClosedBelow.lean`][closed] and
[`lean/SSA/RA/AdequacyRuns.lean`][adequacy]. Krishnaswami also describes
these results in `notes/concurrent/lean.md` and
`notes/concurrent/total-runs.md` at
`855e16a92b3a718e5f7d7d28972118c2f2ec1ad8`. The `lean/` tree there
is identical to the tree at the second revision.

## Which flag does a rule use?

To type a region `r` at the effect of `s`, supply the original typing of
`r`, an equation from `r` to `s` at flag `b'`, and a partial typing of `s`.
The rule needs permission `R b' .eqEffectReg`. The parallel label rule
needs `R b' .eqEffectLab` and equality after clearing the effects of the two
label types. The conclusion is a typing judgement with flag `false` in
either mode. The equality flag is independent of the partial or total mode.
The premise at `false` remains available.

The [unrestricted rules][rules] reuse `SSA.Vff77e904.Ref.CJudg`,
`CEffAlg`, `CLaw` and the ordered enumeration `SSA.Ref.CRuleD16`.
They retain the partial-only `.roInv`. The [generator][meta] selects
the differing premise's flag for the two named exceptions. For every other
rule, `Ref.CStep.flag_eq` identifies the step index with the conclusion's
flag. `Ref.CDerOn.step` returns **both** a rule and an index.
The [clients][client] derive each exceptional step with index `true`
and conclusion flag `false`, embed an earlier derivation, and exercise
the generator on a second inductive. The index examples refute an
unconditional `flag_eq`. They impose no semantic interpretation of the
arbitrary premises.

### Command syntax

Krishnaswami's `derive_rule_set I as E, J at f` has an optional
`with c₁ … cₙ` clause. The unregistered
`SSA.Va743ddf4.Ref.ruleSetSyntax` stores the original grammar and syntax
node tag `«commandDerive_rule_set_As_,_At_With_»`. It is a
`Lean.ParserDescr` value for inspection. It installs no parser.
The overlay maps the original generated name to this value.

In Silmaril the earlier registered command still handles the plain form.
The other registered command requires the clause, and can also reuse a
qualified enumeration. Thus the two live rule-set forms have different
syntax node tags. `derive_rule_step` accepts the optional clause in one
command. The client elaborates all four forms in a public section and
checks their constructor types, including the position of the permission
argument. The compiler comparison checks both the original rule-set
descriptor and the live step descriptor against the source.

## Which hypothesis is needed?

| Result in `SSA.Va743ddf4` | Effect-transfer restriction |
| --- | --- |
| `Ref.CDerOn.typing`, [`Ref.CDerOn.gen`][gen] | Exclude both transfers at **every** flag. Generation also requires the generating rules and excludes `R false .roInv`. |
| [`SC.Std.CEq.teqAt_ctx_std_inner`][ctx] | The inner equation has flag `false`. Both the equation's rule set and the typed context's rule set exclude `.acquire1` at every flag and both transfers at `true`. |
| [`SC.Std.CEq.ctxEq_std_seg`][seg] | Exclude both transfers at `true` (`hEE`) and `.acquire1` at every flag. Keep the true-flag determinacy and uniformity premises. |
| [`SC.Std.CEq.ctxEq_std`][runs], [`SC.Std.CDerOn.reg_std`][det], [`RAV.sound_ra_std`][ra] | Both flags are available. Full uniformity stays conditional on enabling `.fixUnif` at either flag. |

`Ref.CRule.EqEffFalse` allows all rules at `false` and excludes the two
transfers at `true`. `Ref.CRule.WithEq.noEqEffect` preserves exclusion
at every flag when adding equality rules. The generic order results require
the appropriate inclusion in the semantic order at each enabled flag.
The standard interpretation discharges this obligation on runs.
Krishnaswami's [lock example][lock] separates pool comparison from term
equality. It does not establish unsoundness of true-flag transfer.

[Hereditary validity][total] also follows for total region and label
derivations through `SC.Std.CDerOn.totCl_std` and `totCl_std_lab`.
They use the same `hU` as the judgement on runs. Krishnaswami's
`lean/SSA/SC/Std/TotCl.lean` is unchanged at the first pin, but its two
statements depend on the changed inductive. The same applies to
[validity below total witnesses][below], [derived rules for fork and
join][fork], and [standard substitution][subst]. The new derivations
reuse the preceding effect and law lemmas at `SSA.V2cf150ea`.

## Closed programs

In `SSA.Va743ddf4`, `RAV.run_triple_std_noUnif` concludes a **partial**
triple for the erased program under the standard RA machine.
`SC.Std.CDerOn.run_tripleTotal_below_std_noUnif` transfers a **total**
scheduler triple from the typed right program to the left program of a
derived equation. Both [clients][client] retain the initial heap
premise. The SC theorem also retains the total exit observation on the
right. Each proof discharges the earlier implication from `.fixUnif` by
excluding the rule at both flags. Neither excludes `.roInv` or
`.fixUnifN`. The clients enable every rule except `.fixUnif`.

The second author revision replaces the two `_noRo` declarations.
Silmaril retains `RAV.run_triple_std_noRo` and
`SC.Std.CDerOn.run_tripleTotal_below_std_noRo` in the same namespace
with their original explicit `_hRo` argument after `hU`. The
[compatibility import][ends] keeps the previously published
`SSA.V48b69ab8` names as theorem aliases, exercised by the
[earlier clients][endclient].

## Reproduce the checks

Run at the repository root. These opt-in headers leave the default
imports and previous versions intact.

```sh
set -eu
m=Silmaril.SSA.Krishnaswami
t=tests/ssa/krishnaswami
d=$(mktemp -d)
make check CHECK_TARGETS="+${m}EqEffect.Thms +${m}NoUnifEnds.Thms +${m}PartialRo.Thms +${m}Step2.Thms +${m}Switch.Thms +Silmaril.SSA.RunEffects.Heap.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/EqEffectAudit.lean" map "$d/overlay.tsv"
for v in EqEffect NoUnifEnds; do
  lake env leanchecker --fresh "${m}$v.Thms"
  lake env lean -DautoImplicit=false -DwarningAsError=true -R "$t" -o "$d/$v.olean" "$t/$v.lean"
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh "$2"' sh "$d" "$v"
done
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/Step2.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/partial-ro/Client.lean
node "$t/check_docs.cjs"
```

The [audit][audit] checks reachability, exports, proof forwarding, ownership
and transitive axioms. It allows repeated generated equation theorems only
at the same type. The two-column overlay maps author names to kernel
names. Replace exact keys in an earlier name map before using longest-prefix
lookup. All targets are in `SSA.Va743ddf4`. For the first pin omit the two
closed `_noUnif` rows. For the second omit their two `_noRo` counterparts.
The audit checks the aliases separately, including binder names,
explicitness, public reachability and forwarding to the canonical proofs.

With a local author checkout containing the three commits, run
`lake env python3 -B tests/ssa/krishnaswami/check_eq_effect.py "$SSA_V2"`.
The [runner][runner] builds temporary references with the repository
toolchain, applying compatibility edits only to unchanged imports. It
verifies the exact changed paths and digests, compares the declarations
at both pins, then follows dependencies through types, bodies and inductive
constructors. The first comparison finds 545 direct changes and 470
additional affected names inside the 70 files. It also covers earlier
declarations needed to state or prove the new results, including the
typed-context, generation and congruence families.

The comparison checks 1,221 header signatures plus the two later
signatures, including binder names, explicitness, constructor order,
indices and recursor rules. It expands generated helpers, translates
historical names and matches nested projections to their earlier fields.
The proof comparison uses expression equality. 640 bodies match at the first pin and both bodies match at the second.
Eight proofs additionally
unfold marking substitutions. For six generic tactics (`substOK`,
`frameOK`, `stoupOK`, `simAtOK`, `prod_eta_conv` and `sum_eta`),
the elaborated terms differ. The runner checks the scripts with explicit
spelling and rewrite changes, and the kernel checks the translated
original witnesses against the public statements. This comparison covers
the selected files and their ported support declarations. The original
rule-set descriptor is included. Live registrations and on-demand equation
lemmas are outside the signature count.

## Trace the complete author build

For a separate coverage check use a clean local checkout at
`a743ddf418004dd17b504a146be59e99a84b64d5` and its own Lean 4.34
toolchain. Keep the absolute overlay path from the preceding check.
The process reads the complete `SSA` import from that checkout.

```sh
audit="$PWD/tests/ssa/krishnaswami"
(
  cd "$SSA_V2/lean"
  test "$(git rev-parse HEAD)" = a743ddf418004dd17b504a146be59e99a84b64d5
  test -z "$(git status --porcelain -- .)"
  lake build SSA
  lake env lean -R "$audit" -DwarningAsError=true -DautoImplicit=false \
    --run "$audit/EqEffectAudit.lean" trace "$d/overlay.tsv"
)
```

Starting from `CDer`, `CDerOn`, `CStep`, `CRule.WithEq` and
`CRule.EqEffFalse`, the compiler finds 1,173 named SSA declarations
through types, constructors and definition values, and 1,204 when
theorem bodies are included. Every name must have a unique mapping
to the first version. This checks the scope of the rule change across
unchanged files. It makes no claim about unrelated SSA declarations.

[api]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/Thms.lean
[closed]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/ClosedBelow/Thms.lean
[adequacy]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/RA/AdequacyRuns/Thms.lean
[ends]: ../../../Silmaril/SSA/KrishnaswamiNoUnifEnds/Thms.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/Generic/Calculus/Conc/Rules/Defs.lean
[meta]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/Generic/Calculus/Conc/MetaRules/Defs.lean
[gen]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/Generic/Calculus/Conc/MetaGen/Thms.lean
[ctx]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/EqTEqCtx/Thms.lean
[seg]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/EqPoolThr/Thms.lean
[runs]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/EqPoolHolesRuns/Thms.lean
[det]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/DetConv/Thms.lean
[ra]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/RA/SafetyRunsErase/Thms.lean
[lock]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/LeTEq/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/EqEffect.lean
[endclient]: ../../../tests/ssa/krishnaswami/NoUnifEnds.lean
[audit]: ../../../tests/ssa/krishnaswami/EqEffectAudit.lean
[runner]: ../../../tests/ssa/krishnaswami/check_eq_effect.py
[total]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/TotCl/Thms.lean
[below]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/TotBelow/Thms.lean
[fork]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/Generic/Calculus/Conc/MetaDerived/Thms.lean
[subst]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/MetaAx/Thms.lean
