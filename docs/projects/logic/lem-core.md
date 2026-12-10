# Linked Lem expressions

Import [`Silmaril.Logic.Lem.Core`](../../../Silmaril/Logic/Lem/Core.lean)
for a total functional fragment of Lem, its Lean interpretation, a translation
to sorted internal HOL and an institution of Boolean assertions. The input is
**already linked**. The checker cannot certify how a source name was resolved.

The language reference is Mulligan, Tuerk, Owens, Gray and Sewell,
[*Lem Manual*](https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html)
(HTML SHA-256 `c85516746f0649a4a444e3d2ffa318f270fcba72aec251ce88d313c0e34fbbd4`).
This development gives a semantics to a subset of the constructs described there.
It does not verify the Lem translator.

## Interface to a linker

[Definitions](../../../Silmaril/Logic/Lem/Core/Defs.lean) ·
[Typing and translation laws](../../../Silmaril/Logic/Lem/Core/Thms.lean)

1. Resolve module paths, imports, aliases and overloads in the source environment
   (§§3.2, 6.1, 7.10). Assign each declaration an identity in `F.Const s`,
   indexed by its scheme `s`. Identities with the same scheme can be distinct.
   `F.sum G` keeps the two sets of identities disjoint.
2. Elaborate types and supply all type arguments in declaration order (§§7.3, 7.8).
   `Scheme` binds `arity` parameters in `body`. A `Ref` supplies a symbol and
   a vector of monotypes, possibly mentioning the caller's parameters.
   `Ref.type` substitutes them simultaneously. `Ty.denote_subst` proves that
   this gives the same pointed carrier as interpreting the body at the
   instantiated parameter assignment.
3. Produce `Linked F n d` using Boolean literals, resolved references, local
   indices, annotated lambdas and applications. Index zero is the nearest
   binder. Local variable types come from `Γ : Ctx n d`. A monomorphic
   `let x = u in t` lowers to `(fun x -> t) u` (§7.5).
4. Use `l.infer Γ` to recover the result type and intrinsic term together.
   For a declaration of scheme `s`, supply `l : Linked F s.arity 0` and
   use `l.check Fin.elim0 s.body`. Both return `none` on type error.
   Scope, arity and symbol identity are enforced before this step.
5. Collect the checked bodies for new symbols in `Definitions F G`. Each body
   may refer only to `F`. `defs.extend M` interprets `F.sum G` by evaluating
   those bodies over `M`. Repeat in dependency order for later declarations.

`HasType` gives independent extrinsic rules. `hasType_iff_infer` and
`check_isSome_iff` characterize success. `HasType.unique` rules out a second
result type. `Term.erase` forgets intrinsic indices while retaining lambda
domains and global instances. `HasType.recover` runs the checker with a typing
proof. `HasType.erase_recover` and `Term.recover_erase` give both round trips.

## Nominal operators and numeric arguments

A resolved [`TypeCtor`](../../../Silmaril/Logic/Lem/Core/Families/Defs.lean)
records a module path, local name, type arity and numeric arity.
`Ty.named c sizes args` is saturated. Its vectors have types
`Fin c.numArity → Nat` and `Fin c.arity → Ty n`. The linker must enforce
one profile per qualified name, check declaration visibility, expand type
aliases and partition mixed arguments by sort in source order. The core
compares identities and all arguments, including phantom parameters. For
example, `User.id` and `Item.id` remain distinct even if both denote `Nat`.

The manual describes type applications and schemes in §§7.3, 7.7–7.8.
The pinned Lem [parser grammar](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L235-L311)
also distinguishes numeric variables and type variables. `NumExpr k` covers
scoped numeric variables, natural literals, addition and multiplication.
`Ty.specialize` evaluates expressions at an explicit length assignment.
`Ty.specialize_subst` proves agreement with simultaneous numeric substitution.
A numerically parameterized declaration is a family of core schemes or
terms indexed by the chosen naturals. Type arguments can remain polymorphic.
Open arithmetic equality, inference of lengths and the grammar's
[range constraints](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L834-L855)
remain elaborator obligations.

Typing and erasure need no interpretation. To evaluate expressions, provide
a local `TypeModel` assigning each operator a pointed carrier as a function
of the sizes and interpreted type arguments. `TypeModel.bind` installs a
meaning at exactly one head. `TypeModel.unit` is an explicit starting table
for clients using only built-ins. There is no global instance. An
interpretation is total and supplies no evidence of declaration visibility.
See the [sized vector and ID examples](../../../Silmaril/Logic/Lem/Core/Families/Examples.lean).

## Shallow definitions and fragments

The [example](../../../Silmaril/Logic/Lem/Core/Examples.lean) combines
[scalar and list operations](../../../Silmaril/Logic/Lem/Core/Library/Defs.lean)
to define `length` with the scheme `forall 'a. list 'a -> nat`.
[Scoped Lean macros](../../../Silmaril/Logic/Lem/Core/Notation.lean) build
curried applications and expose closed terms as Lean values.

```lean
import Silmaril.Logic.Lem.Core.Examples

open Silmaril.Logic.Lem.Core

local instance : TypeModel := TypeModel.unit

def boolLength : List Bool → Nat :=
  lem_value% Examples.model [⟨Bool, false⟩] Examples.lengthBody

example : boolLength [true, false] = 2 := rfl
```

Type parameters range over small `HOL.Pointed` carriers. Arrows are total
Lean functions. A model supplies one value family per global, at all parameter
assignments. This is unconstrained rank-one polymorphism. There is no
parametricity law or implicit generalization of local bindings.
`Term.eval` looks up variables in a typed environment, closes over it at
lambdas and applies functions at applications. It never fills in an undefined
program with a default value.

A `Hom F G` preserves schemes. Typing is preserved and reflected,
erasure and recovery commute with translation, and `Term.eval_map` gives
equality with evaluation in the reduct `M.reduct f`. If each symbol map is
injective, the two syntax maps are injective. For an independently supplied
implementation on the same carriers, `Term.eval_map_of_agree` requires
equality on every symbol at every type assignment. `Examples.target_eq`
discharges this obligation for replacing the fold with Lean's `List.length`.
The [datatype equations](../../../Silmaril/Logic/Lem/Core/Library/Thms.lean)
hold in the supplied models. A declaration's type alone imposes no such equations.

## Assertions and internal HOL

The [institution](../../../Silmaril/Logic/Lem/Core/Institution/Defs.lean) uses
`Silmaril.Inst.Plain`. A sentence is the universal closure of a Boolean
term over its type assignments and local environments (§6.4). Models interpret
type operators and global symbols together in `Interpretation F`.
Reducts keep the type model fixed. Model arrows are equalities. `Sentence.holds_map` is the
satisfaction condition. `entails_left_iff` applies the existing borrowing
lemma to disjoint extension by unconstrained symbols. Every source model
expands because each additional result type has a point.

[HOL translation](../../../Silmaril/Logic/Lem/Core/ToHOL/Defs.lean) ·
[Interpretation theorems](../../../Silmaril/Logic/Lem/Core/ToHOL/Thms.lean) ·
[Institutional consequence](../../../Silmaril/Logic/Lem/Core/Institution/Thms.lean)

- `ToHOL.typed` translates a typing derivation. `ToHOL.checked` produces a
  kernel-typed term. The signature has type symbols for parameters and naturals,
  families for lists and products, and one primitive per global instance.
  Each numeric specialization of a nominal head becomes a kinded HOL operator
  applied to the translated type arguments. `ToHOL.named_head_inj` recovers
  the identity and numeric arguments from equality of translated types.
- `ToHOL.eval_iff` characterizes the unique HOL result in the **induced**
  family and term models. `ToHOL.entails_iff` compares open sequents at each
  type assignment, quantifying over all bound environments. Every HOL bound
  assignment in the translated context comes from a Lem assignment.
- `ToHOL.entails_of_proves` takes an internal `HOL.Proves` certificate for
  translated premises and a conclusion sharing a context. It gives semantic
  consequence between their universal closures in the Lem institution.
  `Examples.letProof` constructs a certificate by beta conversion.

The [internal HOL model](../../../Silmaril/Logic/HOL/Semantics.lean) erases
subtype predicates. Translated types and terms use neither subtypes nor
choice. The bridge establishes no converse for provability, no translation
of arbitrary HOL models, and no external HOL4 or Isabelle/HOL comorphism.

## Extending the fragment

- A source elaborator must justify name resolution, inference, pattern coverage,
  class dictionaries and type instantiation (§§7.4, 7.8, 9). Lem inline
  expansion (§6.2.3) additionally needs capture-avoiding substitution and
  a denotation law for expanded bodies. The Lean macros take core terms only.
- Lists use structural recursion through a total fold. User datatypes need
  formation, nonemptiness, constructors, eliminators and their equations.
  Recursive groups need termination or a justified alternative semantics
  before admission to this total fragment (§§6.2.4–6.3, 7.7).
- Target selection and `target_rep` (§§6.2.2, 7.13, 8) require evidence
  connecting operations and carriers. For different carriers, lift a
  representation relation through functions and datatypes and prove the
  primitive laws. Matching names or types does not discharge them.

## Build

```sh
lake build --wfail +Silmaril.Logic.Lem.Core.Examples +Silmaril.Logic.Lem.Core.Families.Examples
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Core.Examples +Silmaril.Logic.Lem.Core.Families.Examples'
```
