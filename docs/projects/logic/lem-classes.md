# Class dictionaries in Lem

[Dictionary operations](../../../Silmaril/Logic/Lem/Classes/Dictionary/Defs.lean) ·
[Instance search](../../../Silmaril/Logic/Lem/Classes/Resolution/Defs.lean) ·
[Resolution laws](../../../Silmaril/Logic/Lem/Classes/Resolution/Thms.lean) ·
[Regression cases](../../../Silmaril/Logic/Lem/Classes/Resolution/Tests.lean)

## Qualified schemes

A `Class` identifies a resolved path and an ordered list of methods. Each
method has a [Core](lem-core.md) type over the single class parameter.
A `Requirement` pairs a class with a quantified parameter. A `Goal` pairs
the class with an instantiated monotype. Class equality compares the entire
descriptor. Classes with identical field types and different paths remain
distinct even though their dictionary representations have the same Core type.

`Qualified.lower` prepends a curried dictionary argument per requirement,
in order. `Qualified.subst_lower` shows that specializing this scheme gives
precisely the instantiated argument types and result. `Qualified.apply`
builds an intrinsic Core application. A dictionary is a right-associated
product of the methods with a Boolean terminator. This is a representation
choice for Lem's generated records. `Dictionary.project_pack` proves that
each method projects to its original value when the supplied product
operations have the standard Core interpretation. `Qualified.eval_apply`
uses the Core curried-application law for any model. There are no axioms for
equality, ordering or agreement of distinct instances.

## Overlap, defaults and search

The reference is [reMs Lem at 3802cb04](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd).
The relevant operations are [header checking](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3310-L3362),
[registration and selection](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1014-L1091)
and [residual constraints](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1841-L1873).

1. A table entry supplies a valid `Profile` and a Core symbol for its
   dictionary factory. The ordinary head is a constructor applied to
   distinct variables covering all quantified parameters. The default head
   is the single variable. Explicit constraints exclude duplicates and
   inline classes. Type aliases must already have been rejected in heads.
2. `register` prepends the entry. It returns the previously selected
   ordinary entry for an override warning, if applicable. An old default
   does not trigger that warning. There is no specificity sort.
3. `resolve table depth goal` returns `.found evidence`, `.missing` or
   `.exhausted`. At a bare parameter it emits a requirement. For a rigid
   goal it tries candidates **newest first**, including defaults in that
   same order. [First-order inference](lem-inference.md) matches the header
   against the rigid wanted type. Concrete prerequisites must succeed
   recursively. A missing prerequisite permits trying the next candidate.
4. `Evidence.requirements` lists the abstract prerequisites.
   `Evidence.build` uses supplied Core terms for them, then applies the
   exact factories recorded in the evidence. `synth` combines both steps.
   An unavailable parameter dictionary does **not** restart candidate search.

A conditional default can ask for the same type in another class. Cycles
are possible. This implementation limits the depth of rigid goals. Exhaustion
propagates without skipping a candidate. The caller may retry with a larger
budget. Use `resolve` to distinguish exhaustion from a missing instance.

## What the checker proves

`Derivable` is finite Horn derivability with abstract leaves.
`Selected` requires a derivation at every child and excludes any earlier
candidate with derivable premises. Neither relation calls the resolver.
`Builds` describes dictionary construction from a given environment.

- `matchArgs_eq_some_iff` characterizes one-way matching by equality
  after Core substitution, assuming every quantified parameter occurs.
- `resolve_selected` and `resolve_missing` certify a hit or a miss.
  `Selected.unique` applies to one **fixed ordered table**.
- `Evidence.build_isSome` requires exactly the residual dictionaries.
  `synth_sound` produces selected evidence and a construction derivation.
  `resolve_iff` and `synth_iff` require that search did not exhaust its
  budget. They give no termination bound for arbitrary defaults.

There is no global coherence or assumption that a table extension preserves
previous choices. Numeric parameters, symbolic length constraints and
target-specific class transformations are outside this fragment.

## Build

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Classes.Resolution.Tests +Silmaril.Logic.Lem.Classes.Dictionary.Thms +Silmaril.Logic.Lem.Inference.Tests'
```
