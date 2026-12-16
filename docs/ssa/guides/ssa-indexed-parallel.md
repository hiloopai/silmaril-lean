# Finite parallel binders in LetParIter

**Neel Krishnaswami** wrote *ssa-v2*. The source of the binary
parallel binder, its sequential image and the conditional equations is
*λ_lab with assertions: threads on separate parts*,
`notes/lab-assertions-par.md` §§1.1–1.4, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[authorship and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The indexed extension and proofs here are new Silmaril work. They leave
the pinned calculus unchanged.

Import [`Silmaril.SSA.IndexedParallel.Thms`](../../../Silmaril/SSA/IndexedParallel/Thms.lean).
Names below are in `Silmaril.SSA.IndexedParallel`.
The target is [native LetParIter](../../projects/logic/letpariter.md) and its
[exact equation institution](../../projects/logic/letpariter-institution.md).

## Using the binder

Choose an ordered family `X : Fin k → τ`. Supply `e i : Expr P Γ β (X i)`
for each field and a continuation `b : Expr P Γ (scope β X).2 B`.
The branches all see the original contexts. Only the continuation sees
the new slots. For named fields choose an enumeration `Fin k ≃ I` and
pull back the result types and expressions along it.

| Arity | `gather X e` | `letPar X e b` |
| --- | --- | --- |
| 0 | Unit | The original body |
| 1 | The unique branch | Native `let₁` |
| 2 | Native `par` | Native `let₂` on that fork |
| 3 or more | Right-nested `par` with no final unit | Destructure the head and packed tail, then unpack the tail |

`scope_length` counts the old and new slots. Field 0 is introduced
first. The last field is bound variable 0. `unpack` destructures a
value already computed. Its typed renaming skips the packed slot under
two fresh binders. It never runs a branch twice.
[`map_gather`, `map_unpack`, `map_letPar`](../../../Silmaril/SSA/IndexedParallel/Equations.lean)
commute with instruction relabelling on exact typing derivations.

## Equations and evaluation

`Related z` is native `LetParIter.Equiv z` on the stored derivations.
`gather_congr`, `unpack_congr` and `letPar_congr` lift this judgment.
`gather_swap` exchanges the first branch with the remaining block.
`gather_assoc` flattens the first two fields of a left-nested fork.
Both use native tuple programs to move the result coordinates.
`gather_unit_left` and `gather_unit_right` project away a pure unit.
`gather_serial` equates the fork to left-to-right `pair` when **every**
branch is syntactically pure at `z`. For model soundness take `z = ⊥`.

[Value equivalences](../../../Silmaril/SSA/IndexedParallel/Values.lean)
use the fixed native type model. `fields` decodes the result into a
dependent function. `slots` extends an environment by that function.
Their composition `frame` has an inverse recovering the original
environment and packed value. `fields_permute` specifies each coordinate
of a transported result.

[Evaluation theorems](../../../Silmaril/SSA/IndexedParallel/Semantics.lean)
identify `gather` after decoding with `fork`, which computes a flat tuple
using the chosen symmetric parallel pairing. `eval_letPar_flat` and
`evalShared_letPar` bind this computation once to the extended
environment. `eval_packed` compares the binder with a single `let₁`
followed by `unpack`. `sat_unpack_iff` reflects as well as preserves
equations of continuations because every flat environment is covered.
`eval_letPar_reduct` and `eval_letPar_hom` give the signature and strict
model morphism laws.

## Moving branches and continuations

A change of order must move the results and update every reference
to them. The [scope operations](../../../Silmaril/SSA/IndexedParallel/Renaming.lean)
provide `field β X i` for referring to field `i` and `outer β X` for
referring to ambient slots. `eval_field` and `pull_outer` check these
operations on extended environments, including when types repeat.

| Change | Packed result | Body in the original flat scope | Evaluation theorem |
| --- | --- | --- | --- |
| Supply a packed continuation `b` | Rebuild with pure slot reads | `pack β X b` | `eval_letPar_pack` |
| Move the field at `p i` to position `i` | `permute X p` | `rename (align β X p) b` | `eval_letPar_reindex` |
| Form blocks with field `p ⟨i, j⟩` at position `j` in block `i` | `regroup X p` | `groupBody β X p b` | `eval_letPar_group` |

For permutation, use `p : Fin l ≃ Fin k`. For two enumerations
`e : Fin k ≃ I` and `f : Fin l ≃ I`, take `p := f.trans e.symm`.
For grouping, use block sizes `d : Fin l → Nat` and
`p : (Σ i, Fin (d i)) ≃ Fin k`. The bijection accounts for each
branch exactly once. `finSigmaFinEquiv` gives row-major order when
`k` is the sum of the sizes. Blocks may be empty. The grouped program
runs forks inside a fork. There is no intervening effectful bind.

- [`eval_gather_reindex` and `eval_gather_group`](../../../Silmaril/SSA/IndexedParallel/Group.lean)
  compare the native computations after applying the indicated value
  equivalences. `fields_regroup` specifies each nested projection.
- [`pull_align`, `sat_pack_unpack` and `sat_unpack_pack`](../../../Silmaril/SSA/IndexedParallel/Scope.lean)
  check the renaming and both continuation round trips.
  [`sat_groupBody_iff`](../../../Silmaril/SSA/IndexedParallel/Thms.lean)
  preserves and reflects grouped continuation equations.
  `map_pack` and `map_groupBody` hold on exact typed syntax.
  `pack_congr` and `groupBody_congr` preserve native derivational equality.
- [`fork_natural`, `fork_reindex` and `fork_group`](../../../Silmaril/SSA/IndexedParallel/Coherence.lean)
  apply to any lawful monad with native symmetric pairing. The
  [proof](../../../Silmaril/Proofs/SSA/IndexedParallel/Coherence.lean)
  derives a commutative addition on computations returning multisets
  from pairing and multiset addition. Tagging each value with its
  original index embeds a tuple into a multiset. Reindexing and
  regrouping its finite sum give the two fork laws. An injective map
  on values stays injective on monadic computations, even when some
  field type is empty.
- [`fork_two` and `fork_faithful`](../../../Silmaril/SSA/IndexedParallel/Pairing.lean)
  recover the binary pairing from the finite operations.
  `preserves_fork_iff` characterizes preservation of pairing by
  preservation of finite forks for maps commuting with pure and
  functor map. `model_map_fork` specializes this to strict model arrows.

The general permutation, grouping and continuation round trips are
equalities of computations in **every** native model. We do not
derive new `LetParIter.Equiv` generators from semantic equalities.
The native derivations for swap, reassociation and units are separate.
No completeness of that generated relation is assumed.

## Sequential tuples and tagged sums

Neel Krishnaswami's *λ_iter, EEC with iteration, and the label calculus*,
`notes/lambda-iter-and-eec.md` §§1.1–1.4 at the same revision, gives
the binary sequential language. Here those operations can occur under
a parallel fork, in a loop, or in any other subterm. The new Lean
proofs use LetParIter's exact typing and the existing
[left-to-right sequence](../../../Silmaril/SSA/IndexedProducts/Effects.lean).

For a spelling `s : Spelling p k` and types `X : Fin k → τ`,
use the following [term operations](../../../Silmaril/SSA/IndexedParallel/Syntax.lean).

| Form | Result and evaluation |
| --- | --- |
| `Term.tuple s X e` | Evaluate each field in increasing index order using monadic bind. Return the native product `result X`. |
| `Term.letTuple s X a b` | Evaluate the packed scrutinee once. Enter the flat scope used by `bindPar`. |
| `Term.slot β X i`, `Term.get s X i a` | Read an already bound field, or evaluate and destructure a tuple to select one field. |
| `Term.tag s X i a` | Evaluate the payload and inject it at position `i` into `choice X`. |
| `Term.switch s X a b` | Evaluate the scrutinee once. Arm `b i` sees the original slots and one new slot of type `X i`. |

At zero, tuple construction returns unit. Destructuring an empty tuple
**still evaluates the scrutinee**. A zero-way switch eliminates the
empty type and there is no index for a zero-way injection. At one,
construction and injection expand to the child. Destructuring and
switching become ordinary `let₁`. At two they recover native pairing,
`let₂`, left/right injections and case. Larger arities use the unpadded
right fold. [`tailArms`](../../../Silmaril/SSA/IndexedParallel/Datatypes.lean)
renames older slots under the payload to skip each right-sum temporary.
`variants` is a bijection with tagged dependent payloads.

The names `Term.unit`, `pair`, `let₂`, `inl`, `inr`, `case` and
`abort` still build the corresponding programs. They are now helper
functions. Raw pattern matches should handle `tuple`, `letTuple`,
`tag` and `switch`. The [expansion lemmas](../../../Silmaril/SSA/IndexedParallel/Expansion.lean)
check exact native recovery at the old constructor names. Quotation
uses the chosen profile at every sequential and parallel node.

- [`eval_serial_bind`, `eval_letTuple_serial`, `eval_tag` and `eval_dispatch`](../../../Silmaril/SSA/IndexedParallel/Sequential.lean)
  prove the native evaluation clauses. The same header proves
  relabelling and native congruence for all four operations.
- [`eval_get_tuple`](../../../Silmaril/SSA/IndexedParallel/DataEquations.lean)
  sequences the entire tuple before projecting. `sat_tuple_eta`
  splits once and repacks the values. `sat_switch_tag` retains the
  payload computation and just the selected arm. `sat_switch_eta`
  reconstructs the original sum. These equations hold in every model.
- `sat_letTuple_par` identifies destructuring the packed parallel
  result with the flat parallel binder. `sat_par_tuple` justifies
  serialization when every expanded field is pure at bottom.
  The permutation theorem for parallel forks does not justify
  reordering sequential tuple effects.

## Two ways to present signatures

[`Term`](../../../Silmaril/SSA/IndexedParallel/Syntax.lean) is an
intrinsically typed syntax. `par` forms the packed parallel result.
`bindPar` uses the flat continuation scope. The selected profile
controls the spelling of product, sum and parallel nodes at any depth.

| Profile | Product, sum and parallel spellings |
| --- | --- |
| `binary` | Empty and binary |
| `unaryBinary` | Empty, unary and binary |
| `indexed` | Indexed at every arity |
| `mixed` | Empty and binary alongside arbitrary indexed nodes |

[`Term.expand_quote`](../../../Silmaril/SSA/IndexedParallel/Expansion.lean)
recovers each exact native derivation. `Term.expand_map` and
`Term.quote_map` commute with typed opcode relabelling, including
propositional transports of instruction source and target types.
`Term.indexed_not_injective` exhibits the obstruction to a raw inverse.
A unary fork of unit and unit itself are distinct nodes.
`Term.split` therefore takes the kernel quotient of *exact expansion*.
`Term.class_roundTrip` recovers the original class. This quotient
retains the distinction between different derivations and between
syntactically different endpoints of a generated equation.

1. For any fixed native type system and effect set,
   [`sentences`](../../../Silmaril/SSA/IndexedParallel/Institution.lean)
   gives a bijection at each signature with the original LetParIter
   equation sentences. `map_equate` identifies the institution's
   action with structural relabelling on both representatives.
   `toNative` is a natural isomorphism into the existing
   `LetParIter.Institution.inst`. `coInsIso` packages both directions
   over the identity signature functor. `compare` and `compare_trans`
   compare any profiles coherently. All models and strict arrows are
   retained. `reduct` identifies the full model functor of each
   signature arrow.
2. For simple types `Ty α`,
   [`Profiles.presented`](../../../Silmaril/SSA/IndexedParallel/Profiles.lean)
   takes the existing `IndexedLambdaSSA.Signatures.equivalence p α ε`
   as an argument. This allows nested products **and** coproducts
   in the [indexed signature category](../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Signatures.lean).
   Arrows preserve expanded endpoints and exact effects.
   `Profiles.forward` and `Profiles.backward` compare institutions
   along the signature equivalence. `Profiles.roundTrip` and
   `Profiles.nativeRoundTrip` identify the composite corridors with
   transport along the unit and inverse counit. `Profiles.between`
   changes both profiles. Term judgments are at normalized types.

The following client compares signatures and programs together.
The [checked client](../../../Silmaril/Proofs/SSA/IndexedParallel/ProfileClient.lean)
also specializes both round trips and checks a mixed primitive signature.

```lean
module

import Silmaril.SSA.IndexedParallel.Thms
import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures

/-! # Simple-type signatures and indexed parallel syntax together -/

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open LetIter.ProofRelevant.Semantics
open IndexedProducts (Profile)
open IndexedLambdaSSA.Signatures (Sign equivalence reindex)

universe u v w
variable (ν : Type w) [DecidableEq ν] (p q : Profile)
  {α ε : Type u} [Subtyping (Ty α)] [TypeModel.{u, v} (Ty α)] [Bot ε]

example :
    reindex p (institution ν p) ≅
      ((equivalence p α ε).trans (equivalence q α ε).symm).functor ⋙
        reindex q (institution ν q) :=
  Profiles.between ν p (equivalence p α ε) q (equivalence q α ε)

end Silmaril.SSA.IndexedParallel
```

## Translation validation

The [direct evaluator](../../../Silmaril/SSA/IndexedParallel/Eval.lean)
recurses on the indexed tree. In particular a flat binder consumes
the returned tuple without going through native destructuring.
`Term.eval_expand` equates this interpreter with native evaluation.
`Term.eval_hom` and `Term.eval_reduct` cover changes of models and
signatures. `sat_equate` computes institution truth by direct evaluation
at **all** free and bound environments. `validate` accepts a native
generated equation at bottom purity as a certificate for a candidate.
There is no decision procedure for arbitrary program equivalence here.

The [read-only regression](../../../Silmaril/Proofs/SSA/IndexedParallel/Regression.lean)
joins two reads around a unit field. Selecting the wrong numeric slot
changes the answer from 3 to 9. `wrong_slot` refutes the indexed
sentence, `wrong_native` excludes a generated native equation, and
`translated_wrong_slot` refutes the sentence after tagging primitive
instructions. `canonical` validates the quoted expansion.
`blocked` checks that ignoring a result does not skip its effect.
`reorder_valid` validates the exchange with a corrected slot reference.
`flatten_valid` checks a nested indexed fork with block sizes 2, 0 and 1
against the flat program with its transported continuation in every model.

In `Regression.Data`, a ternary switch inside a fork must distinguish
equal payload types. `selected` returns the ambient value 7 and the
payload 3 for every right input, including an unavailable one.
`wrong_tag` refutes a candidate that changes the tag.
`projected_blocks` and `nullary_blocks` check that projecting a
tuple or discarding a unit result cannot remove an effect.

## Scope

A model fixes the value interpretation and supplies a lawful monad,
lawful Elgot iteration, symmetric parallel pairing and primitive
interpretations. These results concern independent computations with
ordered results. They do not identify parallel with arbitrary effectful
sequencing or license interchanging two effectful continuations.
Krishnaswami's refined regions, frame and locality premises, ghost
operations, scheduler traces and locks require separate comparisons.

```sh
lake build --wfail +Silmaril.SSA.IndexedParallel.Thms
make check CHECK_TARGETS='+Silmaril.SSA.IndexedParallel.Thms +Silmaril.Proofs.SSA.IndexedParallel.Regression +Silmaril.Proofs.SSA.IndexedParallel.ProfileClient'
lake env leanchecker --fresh Silmaril.Proofs.SSA.IndexedParallel.ProfileClient
```
