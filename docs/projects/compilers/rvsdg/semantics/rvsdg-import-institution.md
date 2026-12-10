# Typed RVSDG import equations

This layer specializes the [acyclic RVSDG dialect institution](rvsdg-institution.md)
to named primitive imports with fixed port profiles. It provides shared
named-import infrastructure for typed RVSDG equations without duplicating the
core graph semantics or satisfaction proof.

## Why typed imports and profiles

The core RVSDG institution indexes a `Dialect` directly by ordered input and
output port lists (`Ports (PortType V S) → Ports (PortType V S) → Type v`).
That representation is convenient for generic graph transformations, but
frontends and lowering passes declare a flat set of named primitives rather
than an indexed family of opcodes.

`Imports.Signature` pairs a type `Name` of import identifiers with a function
`profile : Name → Profile V S` assigning each name one ordered input port list
and one ordered output port list over fixed value and state sort alphabets.
Because each name determines a single `Profile`, a name cannot be silently
overloaded at incompatible port signatures. A `Signature.Hom` maps import
names (`mapName`) while preserving their full port profiles exactly
(`preservesProfile`). Such morphisms compose and cover renamings,
identifications (merging two names with the same profile), and inclusions into
larger import tables.
[Definitions](../../../../../Silmaril/SSA/RVSDG/Institution/Imports/Defs.lean)

## Specializing the RVSDG satisfaction law

`Signature.Opcode` turns an import signature `A` into an RVSDG `Dialect` whose
opcodes at `(ins, outs)` are the subtype `{ name : A.Name // A.profile name = ⟨ins, outs⟩ }`.
`Signature.Hom.opcodeMap` lifts a profile-preserving name map to an indexed
`OpcodeMap`, and `Signature.toRVSDG` packages these into a functor
`Imports.Signature V S ⥤ Institution.Signature V S`.

`Imports.Equation`, `Equation.map`, `Imports.Model`, and `Imports.reduct` all
delegate directly to the core RVSDG institution along `Signature.Hom.opcodeMap`:

- Sentences are open equations between numbered acyclic RVSDG graphs with a
  common ordered argument and result boundary.
- Models are total deterministic interpretations of the imports over fixed
  value and state carriers; satisfaction compares the full returned tuple at
  every input, including every returned state port.
- `Equation.satisfaction` specializes `Institution.Equation.satisfaction`
  directly along `Signature.Hom.opcodeMap`, and `Equation.map_id` /
  `Equation.map_comp` inherit functoriality of equation translation.
- `Imports.inst` is defined by functor precomposition
  `Signature.toRVSDG V S ⋙ (Institution.inst V S).I`, so the institution
  inherits the core room functor, model reducts, and satisfaction condition
  without re-proving graph evaluation.
[Theorems](../../../../../Silmaril/SSA/RVSDG/Institution/Imports/Thms.lean)

## Example: renaming, extension, and a state equation

The checked example composes two signature morphisms into
`migrate := rename ≫ includeRenamed : source ⟶ extended`:

1. `rename` renames two state-transforming imports (`step ↦ advance`,
   `stepTwice ↦ advanceTwice`), each with profile `[.state ()] -> [.state ()]`.
2. `includeRenamed` embeds the renamed signature into `extended`, which adds a
   third import reading the state snapshot into a value port
   (`[.state ()] -> [.value ()]`).

In `source`, `equation` equates two sequential `step` calls against a single
`stepTwice` call on the state port. In `extended`, `targetModel twice`
interprets `advance` as `Nat.succ` and `advanceTwice` as `Nat.add · twice`:

- **Satisfied case (`twice = 2`):** the equation holds in
  `reduct migrate (targetModel 2)`, and the institution's room map transports
  satisfaction to `(importInst.I.map migrate).sen equation` in `targetModel 2`.
- **Falsified case (`twice = 3`):** evaluating the equation at initial state
  `0` yields state `2` on the left and state `3` on the right, refuting the
  reduct and, via `Equation.satisfaction`, refuting `Equation.map migrate equation`
  in `targetModel 3`.
[Example](../../../../../Silmaril/SSA/RVSDG/Institution/Imports/Examples.lean)

## Scope: step-action models vs. ABI and dynamic loading

This layer is a **semantic signature interface** for typed acyclic RVSDG
equations, not a binary ABI, calling-convention, memory-layout, or
dynamic-loading specification. Fixing a `Profile` fixes abstract value, state,
and control port lists; it does not specify register allocation, calling
conventions, object-file symbol tables, or runtime symbol resolution. For
interprocedural RVSDG module linking and call semantics, see
[linking and invoking RVSDG modules](../interprocedural/rvsdg-module-linking.md).

Step-action and finite-script models consume this layer through four entry
points:

- `Signature.call` turns a declared import name into a typed opcode at its
  profile.
- `Signature.bind` wires a primitive import call into an RVSDG `Term` region
  and exposes its outputs to the continuation.
- `Term.toGraph` freezes the region into a numbered `Graph` suitable for
  `Imports.Equation`.
- `Model.ofImports` builds a total deterministic `Model` from one callback per
  import name (with `Model.ofImports_run_call` simplifying evaluation at
  `A.call name` directly to the callback).

Because models are total and deterministic and satisfaction observes the full
returned tuple, step-action semantics thread mutable state explicitly on state
ports and represent traps or faults as explicit result/control values routed by
acyclic control flow (`γ`). Loops (`θ`), partiality or divergence, and dynamic
linking remain outside this acyclic layer.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.RVSDG.Institution.Imports.Examples
scripts/check-layout.sh
lake env leanchecker Silmaril.SSA.RVSDG.Institution.Imports.Thms
lake env leanchecker Silmaril.SSA.RVSDG.Institution.Imports.Examples
```
