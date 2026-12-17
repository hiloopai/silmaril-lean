# Carrying a read-only invariant through a total SSA judgement

**Neel Krishnaswami** designed the concurrent calculus and proved its
metatheory in [*ssa-v2*][notice]. His decision 78 gives total typing its
own read-only rule. This guide covers the generic calculus. See the
[SSA guide](README.md), [typed contexts](krishnaswami-lift-generic.md)
and [equality premise flags](krishnaswami-eq-effect.md) for the earlier
interfaces. Silmaril adds versioned headers, a comparison with the
previous calculus, clients and checks.

## Choose the rule by mode

Suppose region `r` is typed with precondition `P`, effect `ε` and
stoup type `L`. The stoup describes the available exits. Both rules
require `𝓔.pred .ro ε` and keep the mode of the premise. Choose an
invariant `F'`, a separate frame `F` and a continuation effect `δ`.
The new precondition is `(P.and F').star F`, the new stoup is
`((L.and F').star F).seq (𝓔.fx δ)`, and the new effect is `𝓔.seq ε δ`.

| Mode | Constructor of `CDerOn` | Required lockset independence |
| --- | --- | --- |
| Partial | `.roInv hc d hro F' F hF' δ` | `CAssn.LocksetFree F'` |
| Total | `.roInvTot hc d hro hL F' F δ` | `LTyR.LocksetFree L` |

Here `hc` enables the indicated rule at flag `false` and `d` types
the original region. Omit `hc` for the unrestricted family `CDer`.
In total mode the invariant can remember the exact lockset. At every
environment `γ` and exit value `e`, the **original** assertion
`L.at γ e` must remain true when the lockset of the obligation token
is changed. [Reindexing][model] preserves this property. Separating
conjunction preserves it when the added assertion is also lockset-free.

### Try a jump

```lean
module

import Silmaril.SSA.KrishnaswamiRoTot.Generic.Thms

open SSA.V029ee33c.Ref

#check CDerOn.roInvTot
#check LTyR.LocksetFree.map
#check CDerOn.iff_previous

example : CRule.NoRo (fun _ => CRule.NoRoInv) := CRule.noRo_noRoInv
```

The [complete client][client] derives `.app .stoup v` without assuming
a typing or a read-only premise. At the unit effect, the algebra
supplies `pred_one .ro`. The exit accepts any resource. `jumpToken`
adds `obsA T Γ m O`, an obligation token with level `m` and lockset
`O`. `tokenEntry` witnesses the precondition and `tokenExit` computes
the exit assertion at every returned value. Given an environment and
a second, distinct lockset, `tokenReadsLockset` proves that the same
invariant fails the partial rule's premise. That rules out this
application of the partial rule. It makes no claim about other
derivations of the judgement.

## Which derivations can I transform?

All names below are in `SSA.V029ee33c.Ref`. Import the [aggregate][api]
or the individual theorem headers in the [file inventory][files].
The model, judgement, effect algebra and laws remain shared.

| Operation | What to supply or expect |
| --- | --- |
| [Step induction][rules] | `CDerOn.induction_step` supplies each premise together with the induction hypothesis. `CDerOn.step` returns the enabled name and flag. Both read-only rules use `false`. Each effect transfer uses its equation's flag. |
| [Value substitution][subst] | `CDerOn.subst_typing` needs consequence, exclusion of both transfers at every flag, and a typing judgement. The client's `substitute` works with `roInvTot` enabled. |
| [Framing][frame] and [continuations][then] | `frame_reg` needs frame closure for enabled laws and W1 for enabled name-preserving uniformity. It produces a derivation in `CRule.NoFrame R`. `then_reg` produces one in `CRule.NoThen R`. Neither excludes read-only rules. |
| [Generation][gen] | `cDerOn_iff_gen` needs every `isGen` rule at `false`, `CRule.NoRo R`, exclusion of both transfers at every flag and a typing judgement. These restrictions also matter when using inversion and reduction. |
| [Generic safety][safety] | `CDerOn.safeIn`, `reg_validIn` and `lab_validIn` take a moded safety interpretation, `NoRo R` and exclusion of both transfers at every flag. They do **not** certify a derivation using `roInvTot`. |

`CRule.NoRo R` means `¬ R false .roInv ∧ ¬ R false .roInvTot`.
It leaves `true` unrestricted. `CRule.NoRoInv` is a predicate on
**one name** that also removes both transfers. `NoDetRo` and
`NoDetRoA1` exclude both read-only rules. In the author source,
the SC level theorem `CEq.sound_std_ofDet_lvl` excludes
`R false .roInvTot` and has conditional hypotheses for `det` and
`fixUnif`. The hereditary interpretation has a separate soundness
argument in `SC/Conc/TotClSound.lean`. Neither SC nor RA soundness is
a consequence of the generic typing example alone.

## Reuse an earlier proof

The [comparison][compare] is a Silmaril addition. `CRule.ofPrevious`
maps the 112 earlier names by constructor name, so it preserves names
after the insertion. For any new rule set `R`, use
`fun b c => R b (CRule.ofPrevious c)` in `SSA.Va743ddf4.Ref`.

* `CDerOn.ofPrevious` lifts a derivation with these permissions.
  `CDer.ofPrevious` lifts unrestricted derivations.
* `CDerOn.toPrevious` and `CDerOn.iff_previous` need only
  `¬ R false .roInvTot`. The partial rule and both transfer flags
  may remain enabled.

## Source and checks

The source is `lean/SSA/Generic/Calculus/Conc` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63` through
`8f0221eb387cd6d8c28889dfcb8d7a257952d98c`. In
`notes/concurrent/syntax.md`, see §§1.6 and 3.9. The [inventory][files]
gives SHA-256 digests at both pins for the 19 files changed since
`c93ed2c83d55637022dc372f55ffaeef75a74928` and 11 unchanged files
whose declarations depend on the new families. Only a comment in
`MetaRules.lean` changes between the two pins. The [name table][names]
includes 648 declarations with source ranges, 228 generated declarations
of `CDerOn` and `CStep`, and five additional enumeration helpers.

Silmaril inserts the [constructor][total] into the preceding inductive
signature and runs the existing flag-aware generators. No new parser
is registered. The [earlier command guide](krishnaswami-eq-effect.md#command-syntax)
explains the stored optional rule-set descriptor and the separate
registered forms. The comparison checks that descriptor, the step
descriptor, `ruleFlag` and all 113 constructors of each family.

Run from the Silmaril root.

```sh
set -eu
k=Silmaril.SSA.Krishnaswami
m=${k}RoTot.Generic.Thms
t=tests/ssa/krishnaswami-ro-tot-generic
d=$(mktemp -d)
make check CHECK_TARGETS="+$m +${k}EqEffect.Thms +${k}Lift.Generic.Thms +${k}Step2.Thms"
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/EqEffect.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami-lift-generic/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$t" -o "$d/Client.olean" "$t/Client.lean"
lake env leanchecker --fresh "$m"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

To [repeat the compiler comparison][check], set `SSA_V2` to a clean
author checkout at either pin. Build its `SSA` target using its own
toolchain. The comparator reads two public Silmaril audit files from
commit `0a476027a2d83ca0757d97d5bbcc5480246f1d62` and checks their
digests. With that Git object available locally, run the following
in the same shell.

```sh
ref=0a476027a2d83ca0757d97d5bbcc5480246f1d62
for file in Declarations.lean names.tsv; do
  git show "$ref:tests/ssa/cumulative/$file" > "$d/$file"
done
python3 "$t/compare.py" "$SSA_V2" "$d"
```

The comparison starts with 59 source modules, follows references and
checks 2,821 declarations. It checks kinds, binder explicitness, types,
definition values and recursor rules. It checks the named arguments of
all 881 versioned declarations as well. The theorem statements match
under the name map. Proofs are checked by kernel replay and a separate
[ownership and axiom audit][audit].

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Thms.lean
[total]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/Rules/Defs.lean
[model]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/Model/Thms.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/MetaRules/Thms.lean
[subst]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/MetaSubst/Thms.lean
[frame]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/MetaFrame/Thms.lean
[then]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/MetaThen/Thms.lean
[gen]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/MetaGen/Thms.lean
[safety]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/SafetySound/Thms.lean
[compare]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/Comparison/Thms.lean
[files]: ../../../tests/ssa/krishnaswami-ro-tot-generic/source.tsv
[names]: ../../../tests/ssa/krishnaswami-ro-tot-generic/names.tsv
[client]: ../../../tests/ssa/krishnaswami-ro-tot-generic/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-ro-tot-generic/Audit.lean
[check]: ../../../tests/ssa/krishnaswami-ro-tot-generic/compare.py
