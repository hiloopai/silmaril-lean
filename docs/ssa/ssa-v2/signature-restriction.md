# Strict X1 by restriction of an annotated signature

**Neel Krishnaswami** describes `h*Λ′` in *ssa-v2*,
`notes/concurrent/model.md` §5.14 (decision 53), and states X1 in
`notes/concurrent/theorems.md` §6.6. See the
[credits](../../../NOTICES/KrishnaswamiSSA/README.md) and
[guarded rules](krishnaswami-stage-ops.md) at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`.
The construction and proof below are new Silmaril work.

**Every derivation over the restricted logic transfers to the target with
exactly the same rule selection.** For this strict case the client supplies
no comparisons of contracts or grades and no closure properties of the
rule set. The proof constructs an instance of the
[general transport theorem](signature-transport.md).

## Inputs

* An erased signature map `h : S.Hom U`, a target model `D` and a
  target thread model `V` at `h.thr N`. The certificate
  `p : Restriction h D B` identifies the images of `flip` and `Loc`.
  The thread and lock designations are the images of those in `N`.
  The restricted model uses the target observation policy.
* Target operation family `K`, concurrent effect algebra `H`, region
  axioms `Ay` and rule predicate `R`.
* `g : Restriction.GhostSort V K` chooses a source type for each
  source action `f`, with `(K.sp (h.eop f)).G = h.ty (g.sort f)`.
  This makes the note's “same ghost sort” well typed. There is no
  requirement on target actions outside the image. When only actions
  are added, the base types are unchanged and the choice is immediate.

## Construction and theorems

Names below are in `SSA.SignatureTransport.Restriction`.

| Declaration | Role |
| --- | --- |
| [`effects`](../../../Silmaril/SSA/SignatureTransport/Effects/Defs.lean) | An effect over `Γ` is a target effect over `h.ctx Γ`. Covers the full `CEffAlg` interface, including iteration, substitution, order at the mapped assertion and bounds for generators with an unspecified argument. |
| [`spec`, `specs`, `axioms`](../../../Silmaril/SSA/SignatureTransport/Strict/Defs.lean) | Keep the annotation space, side condition, freshness promise and pre/post/take/put sets at the corresponding argument, ghost value and result. Relate source regions by the target axioms at their images. |
| [`exact_fit`, `grades`, `strict`](../../../Silmaril/SSA/SignatureTransport/Strict/Thms.lean) | Reindex the annotation, rename and cast the ghost term, and derive exchange and freshness in the target. The grade map is identity on each target carrier. |
| `transport`, `transport_of_axioms` | Strict X1 for all four judgments. The latter permits fewer source axioms and tests inclusion only when `law` is enabled. |
| `transport_via` | First change logic with [`AnnotatedTransport.LogicMap`](annotated-transport.md) in the restricted model, then apply strict X1. |

No injectivity assumption is needed. A substitution on the mapped
context is determined by its values on images of variables, even if
base sorts coincide. This gives preservation of identity and
composition needed to build the restricted algebra.

## Limits

This gives the literal restriction and its derivability theorem.
An independently supplied source logic, including any proposed
standard SC logic inside RA, still needs to be related to the
restriction or satisfy the [general tests](signature-transport.md).
The [read counterexample](comparisons/action-grade-bound.md) concerns
the weaker comparison by a grade bound and still applies there.
Strict transport proves no machine soundness, validity of the target
specifications or reverse implication for derivability.

## Public client

```lean
module
import Silmaril.SSA.SignatureTransport.Strict.Thms

open SSA SSA.Designated.Ref SSA.SignatureTransport
open SSA.Nom SSA.SepAlg
open SSA.Specified.Ref (OpSpecs)
open SSA.Lockset.Ref (CDerOn)

example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S U : Sig} {h : S.Hom U} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
    {D : Model A B' W} (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
    {K : OpSpecs V} (g : Restriction.GhostSort V K) (H : CEffAlg V) (Ay : CAx V)
    (R : Bool → SSA.Ref.CRuleD16 → Prop) {j : CJudg (p.thread V) (p.effects V H)}
    (d : CDerOn (p.specs V g) (p.effects V H) (p.axioms V Ay) R j) :
    CDerOn K H Ay R ((p.annotations V).image id j) :=
  p.transport V g H Ay R d
```

The [checked client](../../../tests/ssa/signature-transport/Client.lean)
supplies the ghost sorts for `Sig.addOps` and constructs a derivation
that returns the operation's result to the stoup using just `app`,
`stoup` and the ordinary or fresh operation rule. See the
[build, audit and replay commands](signature-transport.md#reproduce).
