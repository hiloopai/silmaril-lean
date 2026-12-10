# HOL4 as a target for Lem

Import [`Silmaril.Logic.HOL4`](../../../Silmaril/Logic/HOL4.lean) for a resolved,
typed fragment of HOL4. The [example](../../../Silmaril/Logic/HOL4/Examples.lean)
follows Lem's `Function.flip` through its `combin$C` target representation to
a local HOL4 definition. It proves the argument-order law in two rooms and
constructs a model satisfying both defining equations.

```sh
lake build --wfail Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.Examples
```

## What the target records

The reference implementation is the **standard HOL4 kernel** at
[`b92a6db59ff2b41870fb3481adec0323bdb8803f`][hol]. Its theory-qualified
identities, ancestry lookup and constant type matching determine the input
boundary. [Silmaril's sorted HOL](../logic-hol.md) supplies the proof kernel,
type judgments, environments, pointed carriers, equality and selection.
The HOL Light institution elsewhere in the library concerns a separate calculus.

| HOL4 source | Lean representation |
| --- | --- |
| [`Type.mk_thy_type`][types] | `QName` is a pair of strings. `Fam O n k` has `n` schematic parameters and still needs `k` arguments. An external operator carries a lookup proof. Argument and term types must be saturated. `min$bool`, `min$fun` and `min$ind` have dedicated constructors. |
| [`Term.mk_thy_const`][terms] | A signature returns one scheme per qualified key. An `Instance` supplies a simultaneous substitution. `Term.const` requires the visible scheme and has the resulting type. Two visible instances with the same key and type are equal by `Instance.eq_of_key_type`. |
| [`KernelTypes.term`][kernel], [`mk_abs`][bind] | `Var.here` and `Var.there` resolve to de Bruijn indices. Open variables occupy explicit context slots. Substitution changes types without merging slots. Application requires identical domain and argument types. |
| [`min` constants][min], [`boolTheory`][bool] | Boolean literals, saturated equality and selection, and universal quantification via equality with the constant-true function. `Term.denote_all_iff` gives the Lean universal property. |
| [`Theory.new_definition`][theory], [`Thm.gen_prim_specification`][spec] | A `Definition` requires a fresh external key, a closed body typed in the old signature and a scheme whose type mentions every parameter. This last condition excludes hidden type variables in the body. |

See the [syntax](../../../Silmaril/Logic/HOL4/Syntax/Defs.lean) and
[instantiation and lowering](../../../Silmaril/Logic/HOL4/Syntax/Thms.lean).
Names stay paired throughout lowering. `local$C` and `combin$C` can coexist.
Bare-name selection, overloaded printing, type synonyms and validating the
ancestry supplied to the translation remain linker responsibilities. This
profile seals `min` and reserves `bool$T`, `bool$F` and `bool$!`. It assumes
a stable snapshot without deletion, redeclaration or stale kernel identifiers.

## Shallow definitions and their guarantees

```lean
import Silmaril.Logic.HOL4.Examples

open Silmaril.Logic.HOL4
variable {O : TypeOps}

def turn : Definition (Signature.empty O) :=
  hol4_def%["demo"$"turn" : Examples.flipScheme := fun f x y => f y x]

hol4_native turnLean for (turn (O := O)) := fun _ _ f x y => f y x with rfl
```

The [quotation](../../../Silmaril/Logic/HOL4/Notation.lean) `hol4%[...]` supports
application, nearest-binder lookup, `fun`, `∀`, equality and `[term]` splices.
The expected type or surrounding applications determine binder types.
`hol4_def%` checks concrete names and freshness. `hol4_native` introduces an
ordinary Lean definition and an `agrees` theorem. Its final argument must
prove equality with the interpretation of the body for all parent models and
ground substitutions. `Definition.eval_native` uses that proof and satisfaction
of the defining equation to evaluate the lowered reference at the native value.

- [`Term.eval_lower_iff`](../../../Silmaril/Logic/HOL4/Thms.lean) equates sorted
  `HOL.Eval` with the recursive Lean interpretation for every ground typed term,
  kernel model and environment. `Term.lower.typing` supplies `HOL.HasType`.
  Use `Term.subst` to specialize a schematic term first.
- [`institution O`](../../../Silmaril/Logic/HOL4/Theory/Thms.lean) varies the
  visible constant declarations by inclusion with type operators `O` fixed.
  Sentences are closed ground Boolean terms. Models form a discrete category.
  `comparison` makes lowering natural along inclusions. `kernelCorridor`
  restricts ambient interpretations to the visible instances. Every model
  expands by assigning defaults to invisible symbols. Hence `entails_lower_iff`
  preserves and reflects semantic consequence. `proves_sound` transfers
  a sorted `HOL.Proves` certificate with its entire hypothesis list.
- [`Definition.presentation`](../../../Silmaril/Logic/HOL4/Definition/Defs.lean)
  translates the parent assertions and adds the defining equation at every
  ground instance. [`expand_models`, `reduct_expand` and `expand_reduct`](../../../Silmaril/Logic/HOL4/Definition/Thms.lean)
  give existence and uniqueness of expansion. `conservative` proves that
  the extended presentation entails a translated old sentence exactly when
  the parent presentation entails it. This is semantic conservativity.

The [model](../../../Silmaril/Logic/HOL4/Defs.lean) uses small pointed Lean types,
full function spaces, classical Boolean equality and the repository's Hilbert
choice. Individuals are interpreted by `Nat`. The target vocabulary excludes
predicate subtypes. Polymorphic assertions range over syntactic ground instances.
Primitive interpretations can distinguish different instance types even if
their carriers agree. There is no parametricity premise or theorem.

## Replaying the backend example

[Lem at `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`][lem] writes
[`new_theory` and `export_theory` scripts][scripts] using
[`Define` for ordinary definitions][backend].
[The library mapping][flip] selects `combin$C`, whose [`C_DEF`][combin]
permutes its last two arguments. In Lean, `Examples.law_entails` and
`kernel_law_entails` retain precisely the local and imported equations
at the instance in question. `switch_models` witnesses them simultaneously.
The regression includes `list$list bool`, repeated type arguments, binder
shadowing, distinct declarations sharing a basename and a kernel beta proof.

For an independent implementation check, use fresh checkouts of both pins
outside this repository. Set `HOL` and `LEM` to their absolute paths.
The replay uses Poly/ML 5.9.2 and OCaml 5.3.0 with ocamlbuild, findlib, num
and zarith. Run the following in an empty directory.

```sh
set -eu
(cd "$HOL" && poly --script tools/smart-configure.sml && bin/build)
make -C "$LEM" bin/lem
export LEMLIB="$LEM/library"
cat > switch.lem <<'LEM'
open import Function
val swap_args : forall 'a 'b 'c. ('a -> 'b -> 'c) -> 'b -> 'a -> 'c
let swap_args f = flip f
LEM
"$LEM/bin/lem" -hol switch.lem
echo '94f05a9f247be043e7b80eb384001489702ae95f9772ba0cb68441cda6b4694a  switchScript.sml' | sha256sum -c -
dest="$PWD"
(cd "$LEMLIB" && "$LEM/bin/lem" -hol -outdir "$dest" -auxiliary_level none bool.lem basic_classes.lem function.lem)
cat > verifyScript.sml <<'SML'
open HolKernel Parse boolLib bossLib switchTheory
val _ = new_theory "verify"
val swapped = prove(
  ``!(f:'a -> 'b -> 'c) (x:'b) (y:'a). switch$swap_args f x y = f y x``,
  REPEAT GEN_TAC THEN PURE_REWRITE_TAC [swap_args_def, combinTheory.C_DEF]
  THEN BETA_TAC THEN REFL_TAC)
val _ = if null (hyp swapped) andalso
           (Tag.isEmpty (Thm.tag swapped) orelse Tag.isDisk (Thm.tag swapped))
        then () else raise Fail "unexpected hypotheses or tags"
val _ = export_theory()
SML
"$HOL/bin/Holmake" -I "$HOL/src/sort" verifyTheory.uo
```

This check allows HOL4's [`DISK_THM` tag][tag] for imported theorems. The
Lean proof uses a hand-transcribed lambda closure of the resolved equation.
It does not consume HOL4 theorem files or establish implementation fidelity.

## Remaining obligations

The linked input must account for imported symbols and target renamings.
A full frontend must validate identifier syntax, free-variable identity by
name **and type**, ancestry and instances. This increment omits HOL4 closures,
primitive implication, general specifications, new type definitions, datatypes,
recursive equations, inductive relations, oracle tags and proof-trace replay.
Lem can emit `Hol_defn` and [auxiliary termination stubs containing
`cheat`][termination]. Such output discharges no obligation here.
Termination, datatype laws, type nonemptiness and any library axioms require
separate evidence before using their equations.

[hol]: https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f
[types]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Type.sml#L83-L136
[terms]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Term.sml#L411-L475
[kernel]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/KernelTypes.sml#L4-L21
[bind]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Term.sml#L751-L760
[min]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Term.sml#L74-L97
[bool]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/bool/boolScript.sml#L73-L118
[theory]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/postkernel/Theory.sml#L1515-L1538
[spec]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/thm/std-thm.ML#L1426-L1461
[combin]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/combin/combinScript.sml#L23-L27
[tag]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/prekernel/Tag.sml#L26-L41
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[scripts]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/process_file.ml#L205-L237
[backend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1249-L1298
[flip]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L64-L69
[termination]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3072-L3086
