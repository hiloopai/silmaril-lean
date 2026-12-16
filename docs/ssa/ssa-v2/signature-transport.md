# Derivability along an erased and annotated signature map

**Neel Krishnaswami** proposed X1 in *ssa-v2*, `notes/concurrent/theorems.md`
§6.6, with morphisms and restriction in `notes/concurrent/model.md` §5.14
(decision 53). At `e12336bd2bf1086fc0c25a4b0fdf748215ba19a5` this is a
plan by induction. See the [credits](../../../NOTICES/KrishnaswamiSSA/README.md),
[designated model and signature maps](krishnaswami-designations.md)
and [guarded rules at this pin](krishnaswami-stage-ops.md).

The new Silmaril theorem
[`SSA.SignatureTransport.LogicMap.transport`](../../../Silmaril/SSA/SignatureTransport/Logic/Thms.lean)
proves a qualified X1 for the actual `SSA.Lockset.Ref.CDerOn`. It preserves
the rule selection, typing mode and equation flag. Both region and label
typings and both equations transfer. The induction includes the typing
premises of concurrent laws and equations used inside typings. No
hypothesis assumes that any derivation transfers. For the literal
restriction of a target logic, [strict X1](signature-restriction.md)
constructs the certificate and works for every rule selection.

## Which model and annotations?

Let `h : S.Hom U` map base sorts, pure instructions and actions, preserving
their argument and result types. Fix a target model `D` and thread model
`V` at `h.thr N`, so the thread and lock sorts are the images of those in
`N`. A [`Restriction`](../../../Silmaril/SSA/SignatureTransport/Model/Defs.lean)
`p` gives the remaining two equalities, for `flip` and the location sort.
The source thread model is `p.thread V`. It shares names, states, closed
formulas, levels, formula meanings and resource parts with the target.
No injectivity of the signature maps is required.

There is an important detail about `observe`. The frozen
[`Model.restrict`](../../../Silmaril/SSA/KrishnaswamiDesignations/Sig/Restrict/Defs.lean)
leaves `Observable` at its default of `True`. A restricted source could
then permit observations forbidden by the target. The new `p.model`
updates that field of `p.raw` to test the reindexed family in `D`
(decision 68). The machine is unchanged. `Restriction.eval` derives the
value correspondence from Krishnaswami's `Model.val_map`. With the
default target policy the new field again reduces to `True`.

| Public API | What transfers |
| --- | --- |
| [`marks`, `value`, `Annotations.term`, `.label`, `.image`](../../../Silmaril/SSA/SignatureTransport/Syntax/Defs.lean) | Computational and ghost marks, annotated formers, arrow summaries and all four judgments. An operation casts its argument and result binder along the signature equations. |
| [`Restriction.env_left`, `.env_right`, `.eval`, `.sub`, `.label_wk`; `value_lg`](../../../Silmaril/SSA/SignatureTransport/Model/Thms.lean) | Inverse environment maps, value evaluation, subtyping, weakening and logical inclusion of a computational value. |
| [`Restriction.term_ren`, `.term_subst`, `.term_ssubst`](../../../Silmaril/SSA/SignatureTransport/Structural/Thms.lean) | Variable renamings and substitutions related on both marked components, and substitution for the stoup. Also computational and ghost weakening, purity and locality. |
| [`Restriction.choice`, `.keepsNames`](../../../Silmaril/SSA/SignatureTransport/Logic/Thms.lean) | Designated choice and the name condition of `fixUnifN` for a pure label. Corresponding pure returns have the same support. |
| [`Restriction.env_supp`, `.fresh`, `.fits`; `Grades.effect_of`](../../../Silmaril/SSA/SignatureTransport/Fields/Thms.lean) | Equal support of environments, the fresh-result fact, a fieldwise test for contracts and a generator test for composite grades. |

The proof derives transfer of the side conditions on observations,
pure facts passed to forked children, precision, held cells, levels,
locksets and well-founded ranks. In particular, `roInv` in partial mode
still requires the **added** assertion to be lockset-free (decision 69).

## Conditions on the logic

[`Grades` and `LogicMap`](../../../Silmaril/SSA/SignatureTransport/Logic/Defs.lean)
compare the supplied source and target logics. For each context the grade
map preserves unit, sequencing, join, parallel composition, weakening,
observation and thread generators, order at translated preconditions
and predicates in the forward direction. The proof needs no general
grade substitution or iteration hypothesis. If `lam`, `app`, `thenReg`,
`thenLab` or `roInv` is enabled, it also requires **equality** of the
recorded predicate summaries. This strengthens the forward implication
in §5.14. Region axioms need only map forward when `law` is enabled.

The operation tests specialize the [logic-only criteria](annotated-transport.md)
at the mapped action and argument. They apply only for enabled rules.

| Rules | Sufficient test |
| --- | --- |
| `op`, `opFresh` | Target call matches the mapped input and continuation. Entailment in place of equality uses `R false .conseq`. The target composite grade equals the requested image or is below it with `R false .subEffectReg`. |
| `congOp`, `congOpFresh` at flag `b` | Same matching test, using `R b .eqConseq` for entailments. No effect bound. |

Exact agreements need none of these extra permissions. For a fieldwise
check choose a target annotation and ghost term satisfying the side and
freshness requirements. Write each source field in the target context,
using `p.post` to align the result binder. The directions are
`pre_source ⊢ pre_target`, `post_target ⊢ post_source`,
`take_target ⊢ take_source` and `put_source ⊢ put_target`.
The last two entailments suffice to construct the target exchange with
the translated frame and remainder. They require no consequence rule.
The more general call test can change the frame, remainder and witnesses.

## When is reflection necessary?

[`Jump.transport_iff`](../../../Silmaril/SSA/SignatureTransport/Jump/Thms.lean)
answers this for a selection containing just `stoup` and `app`. For
any grade function, preserving all judgments of these two rules is
equivalent to `(E.fx ε).le (H.fx (u ε))` at every context and grade.
Here `Fx.le` means that **target predicates imply source predicates**.
To test any `ε`, jump to a unit exit with summary `E.fx ε`. The source
checks the jump by reflexivity. In the target the only label rule
returns exactly the given stoup, so the application must pass the
comparison with its unchanged summary.

With the forward predicate implication in `Grades`, `Jump.fx_iff`
therefore gives equality of summaries as a necessary and sufficient
condition for transport under this rule selection. This does not
establish necessity for larger rule sets where other derivations may
be available.

## Limits

The [standard read counterexample](comparisons/action-grade-bound.md)
rules out the proposal for arbitrary unchanged rule sets from a generator
bound alone. These are sufficient conditions, with no necessity claim
for particular terms. The theorem takes two logic signatures and a
certificate. It does not infer one from erased-signature inclusion, prove
the SC and RA contracts agree or establish their semantic validity.
It does not assume or prove tree transport for arbitrary effectful terms,
erased equality transport, or validity of a restricted machine.
For [denotation, model laws and SC pool reflection (X0, X2–4)](comparisons/signature-restriction.md),
use the semantic theorems for this same restriction and term map.

## Reproduce

```lean
module
import Silmaril.SSA.SignatureTransport.Thms

open SSA SSA.Designated.Ref SSA.SignatureTransport
open SSA.Nom SSA.SepAlg
open SSA.Specified.Ref (OpSpecs)
open SSA.Lockset.Ref (CDerOn)

example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S U : Sig} {h : S.Hom U} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
    {D : Model A B' W} {p : Restriction h D B} {V : ThrModel D.toInterpretation (h.thr N)}
    {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}
    {Ax : CAx (p.thread V)} {Ay : CAx V} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (m : LogicMap p V G K E H Ax Ay R) {j : CJudg (p.thread V) E}
    (d : CDerOn G E Ax R j) : CDerOn K H Ay R ((p.annotations V).image m.grade j) :=
  m.transport d
```

The [client](../../../tests/ssa/signature-transport/Client.lean) checks
fieldwise agreement, constructs a map with pulled-back axioms and tests
the image of an annotated action under `Sig.addOps`.

```sh
lake build --wfail +Silmaril.SSA.SignatureTransport.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/signature-transport/Client.lean
lake env lean -DwarningAsError=true tests/ssa/signature-transport/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.SignatureTransport.Thms
make check CHECK_TARGETS=+Silmaril.SSA.SignatureTransport.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```
