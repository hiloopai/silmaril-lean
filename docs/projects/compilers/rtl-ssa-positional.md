# Normalization into positional λSSA

For admitted cyclic λRTL graphs, normalization induces a natural isomorphism
of denotational institutions onto the observational image in Isotope. In the
stateful powerset model it also induces an operational isomorphism, and the
two commute with adequacy. The [named equivalence](rtl-ssa-adequacy.md) has
a different target and inverse. Here the inverse needs no infinite supply
of register names.

## The comparison

In the namespace `Silmaril.Isotope.Bridge.NamedFlat.Normalization`,
[`blocks_denote`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Thms.lean)
compares three independently defined meanings at agreeing inputs.

| Syntax | Semantics |
| --- | --- |
| Mutable `CFG` | `CFG.Cyclic.Adequacy.denoteRTL` solves simultaneous body equations with the outgoing store. |
| `CFG.Cyclic.Versioning.compile` | `Adequacy.denoteSSA` solves lexical body equations, restoring the captured environment and installing the incoming packet. |
| `NamedFlat.compile` | `Categorical.denoteRegion` interprets the typed positional region `code.erase` as an open Kleisli arrow. |

The proof passes through the [named transfer machines](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Thms.lean),
[versioning](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Version/Thms.lean),
the [elaboration theorem](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Erasure/Thms.lean)
and [categorical erasure](../../../Silmaril/SSA/Isotope/LambdaSSA/Semantics/Erasure/Thms.lean).
The arrow is defined on the region itself, with its captured inputs and
ordered exits. `arrow_eq_iff` proves that its encoded values at all typed
environments detect equality of the arrows, even with an empty exit type.

The model uses a lawful monad, its lawful complete Elgot iteration and a
polymorphic failure absorbing subsequent binds. The tagged value model
undoes pairing without effects. Typed and raw primitives agree on encoded
arguments. Bottom-effect instructions must be pure. Every typed instruction
model admits a raw extension by failure off its input type. The proof
requires no rank, termination, deterministic replies, or program-level
compatibility assumption.

## Operational adequacy

The [operational results](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Operational/Thms.lean)
use `May σ = StateT σ SetM`. Each successful result carries the final
primitive state. The transition relation of a primitive is membership in
its outcome set. Any stateful relation can be interpreted this way.

* `paths_iff` identifies the mutable run, including its final register file,
  with execution of the entry and a finite path of actual cyclic steps.
* `region_returns_iff` identifies membership in the erased interpretation
  with Isotope's inductive `Region.Eval` and `Follow`. The proof covers all
  terms and nested regions, including ill-shaped values and recursive CFGs.
* `compile_eval_iff` relates these two executions in both directions whenever
  elaboration succeeds. `denoteAt_returns_iff` relates the typed arrow to the
  same evaluator for every typed region, regardless of provenance.

A blocked call, failed destructor or silent infinite path contributes no
successful outcome. A possible infinite path does not erase finite answers.
The result does not compare faults, fairness, must termination, step counts,
or divergence predicates. General Elgot iteration need not have finite-path
semantics. `ofTree` and `treeFailure` also instantiate the denotational
comparison with the existing compatible weak interaction-tree models.

## Institutions and the inverse

[`Institution.square`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Institution/Thms.lean)
is equality of the two composites of natural isomorphisms of room functors.

```text
mutable finite paths ───── operationalIso ───▶ positional Eval
        │                                             │
 rtlAdequacyIso                             positionalAdequacyIso
        │                                             │
        ▼                                             ▼
mutable block meanings ─── denotationIso ────▶ positional Kleisli arrows
```

The lower arrow factors through the generated named meanings by
`versionIso` and `elaborationIso` (`via_named`). It works in the general
Elgot setting. The square specializes it to `May σ`.

* Fix [the entry interface](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/ITree/Entry/Institution/Defs.lean),
  atom carriers and effects. The existing flat signature maps preserve
  primitive types and bottom effect. Model categories are discrete. Reduct
  precomposes raw primitives. Realizability by typed instructions is proved
  per primitive. `arrow_ofCompatible` shows that the choice of implementation
  leaves the arrow unchanged.
* A program class is a realized function of all models and typed inputs.
  Equality of these functions implements the observational quotient.
  Sentences compare two classes pointwise in one model, by equality or any
  fixed relation on whole computations. For equality, `satisfies_iff`
  identifies satisfaction with equality of the native arrows.
* [`Image`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Institution/Defs.lean)
  consists of typed tables produced by some admitted source.
  [`mem_image_iff`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Institution/Transfer/Thms.lean)
  characterizes the realized classes among **all** open tables by equality
  of their arrows with one generated table in every model.
* The sentence maps retain the observed functions and change the proof of
  realizability. On representatives the forward map normalizes both sides,
  and any preimages give the same inverse class. The model maps are identities.
  There is no syntactic inverse or claim of surjectivity onto all of Isotope.
  The named block equations require the opcode type in the model universe.
  `transferIso` and `operationalIso` also allow an independent opcode universe.

## Admission and observations

Internal lookup takes the first matching block. Its packet holds the
argument and the current versions of the supported registers other than
the destination parameter. At an exit the observable retains the first
external position, the payload and the effects in the monad. It hides the
register file. `liveOut_denote` exposes selected final registers if
`LiveOut.attach` is applied before compilation and the augmented graph is
admitted.

The typed interface has distinct input names. Admission requires the actual
elaboration and an exact typing of the resulting table. The
[executable elaborator](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Defs.lean)
rejects unbound reads, missing targets and written aborts, even in dead
blocks. The numbering function reserves the exit-list length for an unknown
exit. Accepted jumps have a declared destination. The
[checker](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Typing/Defs.lean)
cannot synthesize unannotated injections. A direct typing proof also suffices.

## Regression proofs

The [checked examples](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Examples/Thms.lean)
include a poll that can exit immediately or overwrite a bit on a back
edge. For every number of repetitions the proof exhibits a return with
the changed bit and the incremented primitive counter. With all replies
disabled the poll and a silent self-loop have equal arrows. The clock
model separates them. A table selecting the second of two identically
named exits is outside even the observational image because named lookup
always selects the first.

```sh
lake build --wfail +Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Thms
make check CHECK_TARGETS=+Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Thms
```
