# Neel Krishnaswami’s λ_iter and its compiled institutions

**Neel Krishnaswami** wrote the typed calculus, relational model and
soundness proofs in *ssa-v2*. The [attribution and permission notice][notice]
records the source revision `80df7eaef18731316a51ccf036a32b6eb662b033`
and third-party provenance. The institution comparisons and examples
here are new Silmaril work. They change no upstream rules or proofs.

## Result and client imports

Take two intrinsic terms of the same effect, input context and result type.
In every relational interpretation, their denotations are equal exactly
when the compiled programs have the same finite returns on all typed inputs.
This works for open terms, arbitrary instructions and nested iteration.

Compilation preserves and reflects satisfaction, but loses syntax.
**The inverse returns a class of source equations.** Two equations
belong to the same class exactly when they have the same judgment and
the same ordered pair of compiled programs. Equality of denotations
alone does not identify equations.

| Import | Public interface |
|---|---|
| [`Silmaril.SSA.CompiledInstitution.Thms`][source] | The source institution and the exact quotient construction |
| [`Silmaril.Calculi.CompiledInstitution.Thms`][api] | Both native targets, their admissibility conditions, three natural isomorphisms and the compiler factorization |
| [`Silmaril.Calculi.CompiledInstitution.Examples`][examples] | Syntax collisions, a typed non-image and separating interpretations |

All names below are relative to `Silmaril.SSA.CompiledInstitution`.
The concrete compiler imports [SSABridge][bridge] in the Calculi region.
The SSA region stays independent of Calculi.

## Exact endpoints

For each effect `ε`, `Source ε S` is the existing
`CalculusInstitution.Equation (direct ε) S`. Its two sides are
`SSA.Tm S ε Γ A`. A [target side][target] is native code with
propositional image evidence. It carries no source term as data.

| Isomorphism in coINS | Source sentence classes | Target sentences |
|---|---|---|
| `Backend.institutions .iter ε` | Intrinsic equations modulo equality after `toIter` | Equations of exactly typed positional LetIter terms |
| `Backend.institutions .region ε` | Intrinsic equations modulo equality after `toRegion` | Equations of actual single-exit compiler outputs |
| `CPS.institutions ε` | Admitted LetIter equations modulo equality after `compileSingle` | The same compiled region equations |

`iter_iff` characterizes the LetIter image by exact native typing at
`context Γ` and `typeCode A`, with no free names. At the lower effect
it also requires syntactic purity. `region_iff` requires literal CPS
compilation of such a term. `region_typed` proves typing and scope.
At the upper effect `represent` covers every exactly typed single-exit
region **up to** the existing operational observation relation.

`Backend.raw` and `CPS.raw` are comorphisms on actual equations
before taking classes. `CPS.chain` identifies their composite with
direct region compilation. `Backend.iso` and `CPS.iso` are the
natural isomorphisms of room functors. `Image.read_compile` and
`Image.compile_read` give the two sentence round trips.
`Image.read_map` proves naturality of the inverse. Readback uses
classical choice of a representative of a unique class.
It does not decide whether an arbitrary raw region is in the image.

## Signature change and models

The [signature category][signature] allows substitution of compound types
for base sorts and noninjective maps of both instruction sets. It checks
their complete profiles. Source substitution goes under every binder.
The [target action][natural] changes the judgment and relabels native
instructions. `iter_map`, `region_map` and `Backend.natural` identify
these actions with compilation after substitution. `compile_map` also
allows arbitrary CPS continuations and variable assignments.

The [source][defs] and targets share the groupoid of interpretations
over Krishnaswami’s relational indexed Elgot Freyd category on types,
at any fixed carrier universe. Pure primitives are functions. An effectful
primitive returns a set of possible results. Iteration uses finite
reachability. The model maps in the isomorphisms are identities on the
whole groupoid. Signature change uses the existing reduct of primitive
interpretations and model isomorphisms.

[Target satisfaction][comparison] calls the native evaluators using
`SSABridge.Relational.step`, tagged base values, packed environments and
unit state. It compares every label and runtime result. `exits_emit`
shows that only label zero and packed, well-typed results can occur.
`test_compile` and `satisfaction` prove the two satisfaction laws.
`test_modelIso` handles model arrows. `linked_iff` compares with
the linked Freyd institution after inlining. `entails_iff` includes
arbitrary premises. None of these tests interprets a target by choosing
a source preimage.

## What the counterexamples distinguish

- `Examples.erasure_collision` varies an unused summand in a case.
  Distinct intrinsic equations compile identically at either effect.
- `Examples.cps_collision` changes the grouping of nested lets.
  The LetIter terms differ and the compiled regions coincide.
- `Examples.immediate_typed` and `immediate_not_image` use a direct
  jump carrying unit. A compiler output passes variables on jumps.
- `Examples.constants_separated` and `constants_collapsed` show
  that identifying opcodes can change truth in a fixed interpretation.
  The satisfaction law compares with the **reduct** of that model.
  `spin_separated` distinguishes a loop with no return from a unit return.

These are different from [the native abort and entry-let countermodels][equations].
`Backend.sound` uses `SSA.Eqv` as sufficient evidence. This development
proves no converse from relational validity to derivability and equates
no competing sets of proof rules. Equality of finite result sets cannot
distinguish all divergent or faulting executions. Arbitrary stateful
handlers, concurrent programs, independently chosen target models and
multi-exit targets are outside these institution isomorphisms.

## Source correspondence and replay

The inputs from the pin are `lean/SSA/Iter/{Syntax,Sem,Eqv,Sound}.lean`
and `lean/SSA/Model/Rel.lean`. See the [port guide][port],
[existing equational institutions][calculus] and [SSABridge relational
adequacy][rel]. The institutions use Silmaril’s [room and corridor
formalization][rooms] and [isomorphism constructors][iso].

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.CompiledInstitution.Examples
SILMARIL_REPLAY_MODULE=Silmaril.Calculi.CompiledInstitution.Thms \
  lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../ssa-krishnaswami.md
[source]: ../../../Silmaril/SSA/CompiledInstitution/Thms.lean
[defs]: ../../../Silmaril/SSA/CompiledInstitution/Defs.lean
[target]: ../../../Silmaril/Calculi/CompiledInstitution/Defs.lean
[api]: ../../../Silmaril/Calculi/CompiledInstitution/Thms.lean
[natural]: ../../../Silmaril/Calculi/CompiledInstitution/Natural.lean
[comparison]: ../../../Silmaril/Calculi/CompiledInstitution/Comparison.lean
[examples]: ../../../Silmaril/Calculi/CompiledInstitution/Examples.lean
[signature]: ../../../Silmaril/SSA/CalculusInstitution/Signature.lean
[bridge]: ../../../Silmaril/Calculi/SSABridge/Defs.lean
[rel]: ../../../Silmaril/Calculi/SSABridge/Relational/Thms.lean
[calculus]: ssa-equations.md
[equations]: ssa-native-equations.md
[rooms]: ../../../Silmaril/Logic/Institution/Basic.lean
[iso]: ../../../Silmaril/SSA/IndexedProducts/Institution.lean
