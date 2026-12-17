# Typing a context and reducing a typed term

**Neel Krishnaswami’s** [*ssa-v2*][notice] proves congruence under a
typed hole and generation for a restricted set of rules. This additive
port makes both results usable with the [whole-lock acquire rule][step2]
and the [partial read-only rule][partial]. It also recovers the generic
laws for reducing, observing and composing terms. See the
[total read-only rule](krishnaswami-ro-tot-generic.md) for the later
calculus and its revised inversion hypotheses.

The source is `lean/SSA/Generic/Calculus/Conc/` at
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. Its Git tree
`19610991702f91cbb3683a752a75276778da6cb6` is unchanged from
`60339516`. The statements and the underlying calculus are
Krishnaswami’s. Silmaril’s compatibility proofs and the adaptation
to public Lean modules are dated 17 December 2026.

## Which rules are needed?

A **context** keeps the typing of every subterm beside the hole.
For example, `CCtxDer.caseL` puts the hole under the left branch
binder and requires a partial typing of the right branch. The
[congruence theorem][ctx] plugs an equation at the type of the
hole. Its output rule set must contain the side rules, the equality
rules at the chosen flag, typing consequence and the specified
fresh-action consequence rule. The laws must be closed under
substitution. With all output rules, use `CCtxDer.cong_cDer`. The
side typings can still use read-only. See
`notes/concurrent/equations.md` §4.4.

A **generation block** describes the last nonstructural typing
rule and the structural rules applied to its result. For a region
it can branch on disjunction, descend beneath an existential,
or close at bottom. For a label it can take a meet or descend
beneath an existential. An equation retains its last rule.

| Operation | Hypotheses beyond the calculus parameters |
| --- | --- |
| Obtain a block from a typing with [`CDerOn.gen`][gen] | `j.IsTy`. At flag `false`, enable every `isGen` rule and exclude `roInv`, `eqEffectReg` and `eqEffectLab`. |
| Derive from a block with `CJudg.Gen.toOn` | Enable the structural block. Its leaves already use the given derivability predicate. |
| Use [`CDerOn.follows_steps_reg`][steps] or `follows_steps_lab` | The generation restrictions, `HasPart`, substitution closure of the relation, and evidence that a single step follows every derivation at the chosen mode. The final mode must be below the starting mode. |

The last result gives an equation in the **full** calculus and a
typing of the reduct with the **original restricted rules**. For
regions, the final effect may differ. Its predicates include those
of the initial effect. See `notes/concurrent/theorems.md` §6.1
(S6)–(S8). The prose sketch in `proofs-syntax.md` (S6) still leaves
the threaded case open. The pinned `MetaGen.lean` proves the typing
result with the exclusions above. This port adds no unrestricted
generation or semantic soundness claim.

## Moving between releases

The [umbrella][api] exports source names under `SSA.V2cf150ea`.
Most are in `Ref`. The embedding results for `LAx`, `LBeta`,
`LTm.Pure` and `VEqv` retain their original positions outside
`Ref`. For a smaller import, use
`Silmaril.SSA.KrishnaswamiLift.Generic.<stem>.Thms`.

| Source stem | Use |
| --- | --- |
| `CtxTy`, `MetaGen`, `MetaInv` | Type a context, generate a block and invert a typing rule. |
| `MetaBeta`, `MetaBetaLab`, `MetaCong`, `Embed` | Reduce regions and labels, follow several steps and embed equations of the label calculus. |
| `MetaEta`, `MetaEtaLab`, `MetaEtaVal`, `MetaFix` | Recover typings for η laws and the derived iteration equations. |
| `AssnLaws`, `MetaDerived`, `OpLift`, `Le` | Derive fork, join, spawn, parallel composition, action and choice rules. |
| `MetaEff`, `MetaLaw`, `MetaLawLeft`, `SafetySound` | Work with effects, closure of laws, observation and conditional safety. |

The [shared names][shared] still resolve to the original declarations.
`CEffAlg`, `CLaw` and `CJudg` come from `SSA.Vff77e904.Ref`.
`CDer`, `CDerOn`, `CEq` and `CStep` come from
`SSA.V60339516.Ref`. New methods on these carriers can be used
with dot notation. Use the qualified **`SSA.V2cf150ea.Ref.CJudg.Gen`**
and **`SSA.V2cf150ea.Ref.CJudg.Follows`** to select the new
definitions. The old predicates on the same judgement still exist.

Silmaril supplies two different conversions.

- [`CDer.toPrevious` and `CEq.toPrevious`][rules] forget the restriction
  on read-only. `CCtxDer.toPrevious` converts the side typings.
  `CCtxDer.ofPrevious` goes back when `¬ R false .roInv`.
- `GenReg.iff_previous`, `GenLab.iff_previous` and
  `CJudg.Gen.iff_previous` hold for **any** rule set and the
  **same** predicate on premises on both sides. Read-only is
  structural and concludes a typing. It can neither be a
  nonstructural leaf nor conclude an equation. This lets the
  proof reuse Krishnaswami’s earlier generation theorem.
  Changing the predicate itself from old to current derivability
  uses the read-only exclusion.

Only three inductive families are new. The [context definition][ctxdefs]
reuses the 41 earlier constructor types, changing the recursive
occurrences and the side typings in twelve constructors. The two
[generation families][gendefs] keep their four and three constructors.
Their `rule` constructors take the current `CStep`.

## Try the public import

This example uses a historical block whose leaves already have
current derivations. Neither effect transfer nor read-only needs
to be disabled to assemble the conclusion.

```lean
module

import Silmaril.SSA.KrishnaswamiLift.Generic.MetaGen.Thms

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
    {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W}
    {T : ThrModel I 𝒩} {𝒪 : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (structural : ∀ c, c.isGen = true → R false c)
    (g : Vff77e904.Ref.CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j) :
    CDerOn 𝒪 𝓔 Ax R j :=
  CJudg.Gen.toOn structural (CJudg.Gen.iff_previous.mpr g)

end SSA.V2cf150ea.Ref
```

## Verification

The [named clients][client] also plug an equation under a branch
binder, derive let-β from one typing and follow several steps.
The [audit][audit] checks public ownership, the three constructor
lists, imports and transitive axioms, including private proof bodies.

```sh
m=Silmaril.SSA.KrishnaswamiLift.Generic.Thms
t=tests/ssa/krishnaswami-lift-generic
make check CHECK_TARGETS="+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false "$t/Client.lean"
lake env lean -DwarningAsError=true -DautoImplicit=false --run "$t/Audit.lean"
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

For a cumulative declaration comparison, overlay the [211 mapping
rows][names] by source name, taking the longest matching name
prefix. They cover 206 direct signature differences, 47 further
declarations in the affected families, and two predicates whose
bodies changed despite identical outer types. The 255 source names
comprise 194 theorems, ten definitions, three inductives and 48
constructors. The seven Silmaril compatibility results are separate.

The optional [report checker][check] reads a kernel comparison
produced with the source and Silmaril toolchains. Run
`python3 tests/ssa/krishnaswami-lift-generic/check_report.py results.tsv`.
It checks the source inventory and requires matching signatures
and definition values throughout all 59 generic concurrent modules,
including the 1,642 names supplied by earlier releases. It also
checks the destination headers for the 255 names above. The checker
consumes the report and does not generate it. The Lean clients and
replay require no external checkout or comparison report.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[step2]: krishnaswami-step2.md
[partial]: comparisons/krishnaswami-partial-ro.md
[api]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/Thms.lean
[ctx]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/CtxTy/Thms.lean
[ctxdefs]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/CtxTy/Defs.lean
[gen]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/MetaGen/Thms.lean
[gendefs]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/MetaGen/Defs.lean
[steps]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/MetaCong/Thms.lean
[shared]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/Defs.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiLift/Generic/Rules/Thms.lean
[names]: ../../../tests/ssa/krishnaswami-lift-generic/names.tsv
[client]: ../../../tests/ssa/krishnaswami-lift-generic/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-lift-generic/Audit.lean
[check]: ../../../tests/ssa/krishnaswami-lift-generic/check_report.py
