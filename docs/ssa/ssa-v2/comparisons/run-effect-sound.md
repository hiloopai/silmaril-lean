# Derived SC equations preserve effects on runs

Every derivation of the [revised standard heap calculus][rules] is
sound with the exit tags and tree predicates of [§7.1][reserved].
This covers both modes and **both equation flags**, with all rules
enabled. In particular, a thread law can establish a stronger
semantic type than the generators assign.

[Neel Krishnaswami][credit] designed *ssa-v2* and wrote the calculus,
SC model and underlying proofs. The rule set here is
`aec6fb553e800aebde68380dab7b86ef6da49fba`. The targets are
`notes/concurrent/theorems.md` T4 and `notes/concurrent/invariant-safety.md`
§§7.1, 7.5 and 7.9–7.10 at
`d3fc7e26a9140566dfc09284fab29b798806d60e`.
Silmaril's proofs on this page date from 17 December 2026.

## From a proof to a type

1. [Standard SC soundness][rank] gives the segment interpretation
   of typings and two-sided pool comparison of equations. It covers
   the fixed heap axioms and unrestricted outer uniformity.
2. [`of_segment_sem`][migration] moves each of the four judgments
   to [`Meaning`][defs]. For typings, (E5) gives the exit and tree
   clauses. Partial safety becomes validity on runs. Total safety
   is retained. For equations, the existing run comparison is kept
   and each endpoint's safety yields validity on runs.
3. [`standard` and `standard_all`][api] compose the two proofs for
   `RunOrder.Ref.CDerOn` and `CDer`. Given a derivable equation,
   `standard_reg_iff` and `standard_lab_iff` transfer **any semantic
   partial type**, even at a different output stoup. Neither the
   donor's type nor its effect needs a derivation.

The [heap client][client] derives the immediate fork/join equation
with flag `true`. The fork/join typing from the generators does not
promise nonblocking. The serial typing promises all three predicates.
The parallel program inherits them all, at an inhabited input with a
fitting start. A second derivation uses the actual `eqEffectReg` rule
with flag `false`.

For the original transfer rules in general SC models, see
[Krishnaswami’s two inner comparisons](krishnaswami-eq-false-order.md).

## Under a program context

[The context rules][ctx] also work in other SC models. They need
a semantic equation on runs, W1, equivariance, no invention, local
actions and [a context typed on runs][holes]. `context_iff` transfers
the surrounding program's exit tags and tree predicate when its
principal cannot stop. With a stop post, `context_nb_iff` transfers
nonblocking relative to that post. Neither asks for separate safety
proofs of the two filled programs.

**Scope.** The original syntax still requires flag `false` at
`eqEffectReg` and `eqEffectLab`. Semantic transfer does not produce
a derivation with that flag. The proof uses the segment theorem in
one direction. It proves no characterization of [external cuts][cuts]
and does not infer total safety from a run equation. Soundness for
arbitrary semantic premises of revised rules is a separate question
from soundness for derivations in the published calculus.
See the [simultaneous rule induction](run-effect-rules.md) for
sufficient conditions and an extension supporting outer effect transfer.

## Reproduce

```lean
module
import Silmaril.SSA.RunEffectSound.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC.Std SSA.RunEffects.Judgment

example {j : CJudg (thr ℕ) (eff ℕ)}
    (d : RunOrder.Ref.CDer (specs ℕ).lift (eff ℕ) (ax ℕ) j) : Meaning j :=
  standard_all d

#check context_nb_iff
```

```sh
lake build --wfail +Silmaril.SSA.RunEffectSound.Thms +Silmaril.SSA.RunEffects.Return.Defs \
  +Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
lake env lean -DwarningAsError=true tests/ssa/run-effects/Standard.lean
lake env leanchecker --fresh Silmaril.SSA.RunEffectSound.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunEffectSound
make check CHECK_TARGETS='+Silmaril.SSA.RunEffectSound.Thms'
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../krishnaswami-run-order.md
[reserved]: ../reserved-effects.md
[rank]: ranked-derivations.md
[migration]: ../../../../Silmaril/SSA/RunEffectSound/Migration/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunEffectSound/Defs.lean
[api]: ../../../../Silmaril/SSA/RunEffectSound/Thms.lean
[ctx]: ../../../../Silmaril/SSA/RunEffectSound/Contexts/Thms.lean
[client]: ../../../../tests/ssa/run-effects/Standard.lean
[holes]: run-cong-holed.md
[cuts]: external-cuts.md
