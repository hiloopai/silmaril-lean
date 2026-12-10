# Linking Lem source files

[Elaboration.Defs][api] links a closed collection of named Lem files for one
target. [Elaboration.Thms][laws] connects their original declarations to
typed terms, a model of their definitions, and the [Lem institution](lem-core.md).
A claim that computes to false is a valid linker output.

```lean
module
import Silmaril.Logic.Lem.Elaboration.Examples.Thms
meta import Silmaril.Logic.Lem.Elaboration.Examples.Defs

open Silmaril.Logic.Lem Elaboration

local instance : Core.TypeModel := Core.TypeModel.unit

#eval (linkSources .hol Examples.sources).map fun d =>
  d.development.claims.map fun c => (c.key, c.value)

#check Examples.verified
```

The input is in reverse dependency order. File `a.lem` defines `let x = true`.
File `b.lem` contains the following declarations.

```lem
import A
assert p : A.x
assert q : let y = A.x in y
```

[Examples.verified][example] has no hypotheses. It proves that `linkSources`
succeeds and that the claims retrieved by the two full keys are assertions.
The first computes to true. The second term is a local binding of the first
with body variable zero. [Core.Examples.letProof][beta] supplies an internal
HOL certificate for the sequent with premise `p` and conclusion `q`. Hence
`q` follows from `p` in all interpretations, and both are true in the
definition model for **every** interpretation of type families. The
[proof][example-proof] reduces the parser by `cbv` and checks the subsequent
link, lookups and term equalities in the kernel.

## Interfaces and guarantees

- `linkSources target sources` takes a list of filename/text pairs. Its
  `SourceDevelopment` contains the parsed inputs, a proof of the parse result
  and a `Development`. `linkFiles` starts with ASTs and makes no claim about
  how their text was parsed. Both return `Except Surface.Diagnostic`.
- A [TypedFile][file] records its fresh name, satisfied dependencies, final
  scope, ordered expression obligations, a scope derivation and typed code
  over the preceding files. The development stores the file chain, public
  interfaces, final `World` and a permutation of the inputs. `ordered` proves
  topological ordering and freshness using only source filenames and imports.
- `Development.exported path type` checks a qualified public name at a
  closed core type. Evaluate `r.term.value b.world.model Fin.elim0` on success
  with result `r` to obtain a Lean value, including a function. `b.claim? key` retrieves
  a claim by its lexical file and module path followed by its label.
- [Specifies][sig], [Lowers][expr] and [Layout][layout] describe source
  types, resolution, expressions and declaration effects independently of
  checker success and fuel. `Lowers.hasType` derives core typing on erased
  syntax. `Checked.check_erase` gives exact core checker recovery.
- Given lexical occurrence `InSources`, `Development.specified` discharges
  any `val`, including in a child module. `defined` needs a selected plain
  binding. [Defines][code] gives agreement with the specification, a body
  lowering before the key exists, its transported lowering, final lookup
  and equality with the body's meaning at every type model and assignment.
  `Extension.reduct` and `lookup` preserve earlier meanings and symbols.
  `key_injective` rules out two canonical keys denoting the same typed symbol.
- `claimed` takes an active claim occurrence. `claim_origin` proves the
  converse for a member of the output. `claims_eq` preserves the precise
  sequence of claim obligations, including scope. `Claim.lowers` and
  `value_origin` justify the final erasure and its value in the original scope.
- `Certificate.entails` requires an internal `HOL.Proves` derivation for
  the translated claim terms. `Certificate.sound` additionally requires all
  premises to evaluate to true in the selected definition model. The kind
  and label of an assertion, lemma or theorem supply no proof. These results
  do not verify external prover output or the upstream compiler.

## Files and scope

The reference is [Lem at 3802cb0][lem], particularly the [dependency
resolver][deps], [compiler driver][driver], [resolved imports][imports],
[typechecker][checker] and [context updates][context]. See the
[surface guide](lem-surface.md) for the manual, grammar and parser tests.

1. Use a simple ASCII basename with the `.lem` extension and capitalize
   its first letter. Directories confer no identity. Schedule on the
   capitalized roots of top-level source imports. Missing files, duplicate
   module names and cycles are errors. Choose the first ready file.
2. As in the pinned driver, filter previously compiled files by **full**
   import paths and the resolved transitive requirements of file modules.
   `mem_startScope_iff` characterizes this filter. Thus `import A.N`
   requests file `A` for scheduling but cannot alone put `A` in scope.
   Use `import A` followed by `open A.N`, or make `A` visible via another
   import. Nested import actions do not request additional files.
3. Resolve every path of a grouped action in the same incoming environment.
   Plain import checks the modules. Open adds their exports to local scope.
   Include also re-exports them. Later names win. A nested module inherits
   visible names and exports only what it publishes. An alias keeps the
   original module identity, including for transitive import computation.
4. Keep canonical names as lists of components. A dot inside one escaped
   name cannot impersonate a module boundary. Locals shadow globals, and
   a value prefix commits a dotted name to field selection. A pending
   specification or an inactive binding can shadow an imported name.
   A reference without a preceding active definition fails.

## Lowering coverage

This table covers [source AST families][syntax]. The parser's production
coverage does not measure semantic coverage.

| Form | Supported | Diagnosed or deferred |
| --- | --- | --- |
| Types and schemes | `bool`, `nat`, `list a`, binary products, arrows, parentheses, distinct explicit rank-one type variables | Wildcards, larger tuples, named families, backend types, length arguments, class and range constraints |
| Signatures and instances | Rigid `val` parameters, optional ASCII alias, explicit or contextually complete global monotype, monomorphic synthesis without `val` | Missing definition, duplicate, late or inconsistent specification, undetermined parameter, unification and inferred generalization |
| Bindings and patterns | Plain nonrecursive values and curried functions, bare or singly parenthesized variables, typed variables, function result annotations | Wildcards, destructuring, constructor, literal, alias and offset patterns, inline and transformation bindings, recursive groups |
| Expressions | Resolved identifiers, Boolean literals, grouping, blocks, annotations, application, infix, lambda, local let, conditional, binary tuple, list literals | Unit, character, string, bit and numeric literals, length variables, vectors and slices, records and fields, cases, quantifiers, sets, comprehensions, monadic and backend expressions |
| Declarations | Modules, aliases, all five source module actions, specifications, plain definitions, closed Boolean assertions, lemmas and theorems | Type groups, inductive relations, classes and instances, active backend directives and imports, open or polymorphic claims |
| Targets | One of HOL, Isabelle, Coq or OCaml, explicit sets, complements and `non_exec` | Document and Lem output targets, simultaneous validation for several backends |

Applications synthesize the function type first. Write `(id : bool -> bool)
true` to supply a polymorphic instance. Each argument is read from a matching
position in the scheme. Substitution into the **whole** scheme must reproduce
the expected type. An arrow signature can supply a lambda's domain. Empty
lists need an element type. A typed result on a function binds inside its
parameters.

The parser fixes source grouping. Infix operators, including `::`, resolve
as ordinary values applied twice. List literals use `Core.Lists` directly.
An annotation such as `(17 : nat)` does not supply the `Num.Numeral`
instance that upstream requires. The initial model gives no source names
to its primitive symbols.

Selection follows the [target sets][targets]. Only OCaml is executable.
Unrestricted lemmas and theorems default to non-executable targets. Inactive
bodies are parsed but do not generate typed obligations. Their claim labels
and simple binding names are reserved. Inactive bindings with unknown scope
effects fail. Backend fixity declarations for other targets leave the
source tree intact. Unlike the upstream multi-target checker, this profile
does not check consistency of inactive bodies. It requires every `val`
to have a definition on the selected target and rejects ASCII alias
collisions. Completeness, sufficiency of the input-derived recursion limits,
and general agreement with upstream are unproved.

## Extending the linker

Add scope effects to `Action` and `Layout`, including new namespace entries
for type and constructor identities. Preserve the original scope on each
`Job`. Extend `Lowers` with independent rules and justify typing and
transport before constructing `Checked` terms in the checker. The
[rank-one inference](lem-inference.md) and [pattern](lem-patterns.md)
interfaces can discharge further expression cases. Link
[datatypes](lem-core.md#admission-and-linking), [relations](lem-indreln.md)
and [recursive groups](lem-recursion.md) with their respective formation and
model hypotheses. They are not currently admitted by this source linker.

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Elaboration.Thms +Silmaril.Logic.Lem.Elaboration.Tests +Silmaril.Logic.Lem.Elaboration.Examples.Thms +Silmaril.Logic.Lem.Surface.Tests'
python3 -B tests/lem/link.py
```

The [offline guards][tests] include shadowing, collisions, unavailable
targets, source ranges, typed function and list evaluation, and failures.
The [optional replay][replay] fetches the pinned revision into a temporary
directory. It needs Git, Python 3.10+, Make, OCaml, ocamlbuild, ocamlfind
and Zarith. An optional local Git repository path replaces the remote.
It compiles Lem's generated OCaml and compares **12 assertion values
across 7 developments**, including false results, and checks **17 matching
rejections** by the HOL-target compiler. This is a finite test of acceptance
and computation. The HOL rejection test does not compare diagnostic text.

[api]: ../../../Silmaril/Logic/Lem/Elaboration/Defs.lean
[laws]: ../../../Silmaril/Logic/Lem/Elaboration/Thms.lean
[file]: ../../../Silmaril/Logic/Lem/Elaboration/File/Defs.lean
[sig]: ../../../Silmaril/Logic/Lem/Elaboration/Signature/Defs.lean
[expr]: ../../../Silmaril/Logic/Lem/Elaboration/Expression/Defs.lean
[layout]: ../../../Silmaril/Logic/Lem/Elaboration/Layout/Defs.lean
[code]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Defs.lean
[tests]: ../../../Silmaril/Logic/Lem/Elaboration/Tests.lean
[example]: ../../../Silmaril/Logic/Lem/Elaboration/Examples/Thms.lean
[example-proof]: ../../../Silmaril/Proofs/Logic/Lem/Elaboration/Examples.lean
[beta]: ../../../Silmaril/Logic/Lem/Core/Examples.lean
[syntax]: ../../../Silmaril/Logic/Lem/Surface/Syntax/Defs.lean
[replay]: ../../../tests/lem/link.py
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[deps]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/module_dependencies.ml
[driver]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L404-L455
[imports]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L343-L354
[checker]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml
[context]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck_ctxt.ml
[targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/target.ml
