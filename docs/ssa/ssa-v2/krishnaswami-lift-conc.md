# Concurrent SC proofs with partial read-only framing

**[Neel Krishnaswami][notice]** developed the rules, semantics and theorems
in `lean/SSA/SC/Conc` of *ssa-v2*. This guide uses revision
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. Import
[`Silmaril.SSA.KrishnaswamiLift.SC.Conc.Thms`][api] for the
[97 versioned declarations][map]. For a smaller import, insert the source
file stem before `.Thms`. The Lean names start with `SSA.V2cf150ea`.
The earlier names keep their original types.

## Which result do I need?

| Goal | File stem and declarations |
| --- | --- |
| Obtain a scheduler triple from a closed typing | `Closed` has `Ref.CDerOn.run_triple` and `run_tripleTotal` for the thread machine. Use the `_model` variants for the underlying model. The `Ref.CDer` variants admit all rules and ask for a suitable equality semantics. |
| Validate a typing on runs or recover its effect predicates | `SoundRuns` has `Ref.CDerOn.reg_validRuns` and `lab_validRuns`. `SoundOrderEq` has `effR_eq` and its region and label corollaries. |
| Use an equation in a larger program | `EqSound` interprets derived equations. `EqPoolHolesT3` compares programs with holes on the thread machine. `EqPoolHolesR` includes comparisons for the extended outcome relation. `EqTEqCtx` and `EqTEqCtxR` test plugs in typed syntax. |
| Reason about ghost erasure | `EraseLayers` has `SC.CtxEqAt.of_er_eq` and `out_er`. `EraseSound` handles equivalent erased terms. `EraseEq` derives an equation and a new typing when the optional erasure to λ_lab succeeds. |
| Use the standard model's formula for the empty resource | `MetaStd` has `SC.Std.cder_spawn`. It keeps the precision condition and, in total mode, the no-held-cell condition. |

The [pool orders](krishnaswami-pool-orders.md) use the names in the
pinned text. Under `SSA.PoolOrders.SC.EqSem`, `pool` compares runs
and `poolS` uses the four-clause order. The two interpretations have
different obligations for the thread laws.

Two restrictions are easy to miss. `Ref.CDerOn.effR_eq` allows inner
equation-to-effect transfer but excludes `roInv` at **both** flags. Its
premises include validity of action effects, the exclusion of an empty
success set, the conditional `NoAcquire1` obligation and typed equality
of valid axiom instances. `Ref.CDerOn.erase_reg` instead needs the
structural rules, `HasPart`, and excludes `roInv` and both equation-to-effect
rules at flag `false`. Its equation can use all rules. Its output
typing uses the input rule set and preserves each input effect predicate.
The premise `r.erase = some u` excludes thread formers.

## Reuse a proof from the preceding calculus

Krishnaswami restricted `roInv` to partial typing by
`60339516e2b6f1faa0aac140207081adfca4c53e`. A total typing can first
be weakened to partial. The rule then requires a lockset-free invariant
and concludes a partial typing. The judgement and effect algebra from
`ff77e9047eafd3ef8dc127ac841d28152639861d` still apply.
Even unchanged text in SC/Conc can acquire a different type when it
imports the revised rules.

[`SC.CtxEqAt`][ctx] quantifies over one-hole region contexts. At every
state satisfying the outer precondition with a compatible frame, the
two plugs have equal scheduler outcomes and neither faults. Some contexts
require a side typing, so the rules determine which tests are available.

Silmaril adds two comparison lemmas to the author's predicate.

* `SC.CtxEqAt.ofPrevious` takes equality in the preceding calculus to
  equality here. Convert each revised context to a preceding one and
  apply the old equality to it.
* `SC.CtxEqAt.iff_previous` also gives the reverse implication if
  `¬ R false .roInv`. Under that condition, the earlier side typings
  convert back. No unconditional converse or unrestricted reflexivity
  is asserted.

The [client][client] builds the test `slet stoup [·]`, where the label
returns the current stoup unchanged. Only the stoup rule is enabled for
the side typing. This is enough to type the context and use both directions
of the comparison.

```lean
module

import Silmaril.SSA.KrishnaswamiLift.SC.Conc.Thms

namespace SSA.V2cf150ea.Client

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Sg : Specs I.toInterpretation} {𝓔 : Ref.CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {r r' : CTm T Γ ξ l .reg}

def stoupOnly (_ : Bool) (c : CRuleD16) : Prop := c = .stoup

theorem sideTyping (μ : Mode) :
    Ref.CDerOn Sg.lift 𝓔 Ax stoupOnly (.lab μ L (.stoup (ξ := ξ)) L) :=
  .stoup rfl μ

theorem typedTest :
    Ref.CCtxDer Sg.lift 𝓔 Ax stoupOnly L P
      (.reg L (.sletR .stoup (.hole (ξ' := ξ))) P) :=
  .sletRegR (sideTyping .part) .hole

theorem sameTests :
    SC.CtxEqAt Sg 𝓔 Ax stoupOnly L P r r' ↔
      Vff77e904.SC.CtxEqAt Sg 𝓔 Ax stoupOnly L P r r' :=
  SC.CtxEqAt.iff_previous (fun h => nomatch h)

end SSA.V2cf150ea.Client
```

In the same client, `outcomes` specializes the equality to that test,
`validSide` proves run validity for the label, and `discardObservation`
removes a ghost observation before an embedded λ_lab body. The last
example uses the author's larger `CRuleD16.NoRoInv` rule set and
computes the successful erasure.

## Proofs and checks

The [name map][map] pairs the author's names with kernel names, including
the context predicate and the results that depend on it. Silmaril reuses
Krishnaswami's preceding results by converting derivations where the
premises allow it. For [context soundness][proof], the validity premise
covers only the revised side typings. The port uses his induction on
the revised contexts directly. The observe-discard proof likewise
constructs the equation in the revised calculus. The comparison lemmas,
choice of proof transports, clients and [audit][audit] are Silmaril
additions.

Run these commands at the project root. The audit checks public name
resolution, unique owners and transitive axiom dependencies, including
private proof bodies. Kernel replay rechecks the imported declarations.

```sh
m=Silmaril.SSA.KrishnaswamiLift.SC.Conc.Thms
make check CHECK_TARGETS="+$m"
t=tests/ssa/krishnaswami-lift-conc
lake env lean -DwarningAsError=true -DautoImplicit=false "$t/Client.lean"
lake env lean -DwarningAsError=true -DautoImplicit=false "$t/Audit.lean"
lake env leanchecker --fresh "$m"
```

See the [earlier effect-transfer guide](krishnaswami-sound-order-eq.md)
and the [SSA-v2 guide](current.md) for other revisions.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiLift/SC/Conc/Thms.lean
[ctx]: ../../../Silmaril/SSA/KrishnaswamiLift/SC/Conc/EraseLayers/Defs.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiLift/SC/Conc/CtxSound.lean
[map]: ../../../tests/ssa/krishnaswami-lift-conc/names.tsv
[client]: ../../../tests/ssa/krishnaswami-lift-conc/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-lift-conc/Audit.lean
