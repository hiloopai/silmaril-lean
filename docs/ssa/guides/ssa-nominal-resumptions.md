# Bounded nominal resumptions

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)**,
*ssa-v2*, `80df7eaef18731316a51ccf036a32b6eb662b033`,
*The monad of threads*, `notes/lab-assertions-monad.md` §§2–3, especially
lines 155–179. The note proposes a final coalgebra
`R X = ν Y. Seg (X + N Y)` and invokes
[Goncharov, Rauch, Schröder and Jakob, *Unguarded Recursion on Coinductive
Resumptions*](https://arxiv.org/abs/1405.0854v4) for a free extension of a
complete Elgot monad. The following are new Silmaril proofs and corrections.
The [source audit](../ssa-v2/coverage/models.md#lab-assertions-monad) and the
pinned development are unchanged.

**The bounded functor has a final coalgebra. The specified operations fail
to make its base a monad.** A size bound suffices for the first assertion.
It cannot establish the claimed monad coproduct with the operations of §2.
For a lawful complete Elgot base, either accessibility or a bounded display
suffices to construct the coproduct with the free complete Elgot monad on
thread nodes.

## The early functor

[The frame conditions](../../../Silmaril/SSA/NominalResumptions/Early.lean)
use the nominal category `HeapSlice.NomSet A`. Its objects have carriers
in `Type`, its arrows are equivariant, and the category lives in `Type 1`.
Atoms have decidable equality and form an infinite type. Fix the nominal
part space H, the frame-compatibility tests and a small bound type K.

* A slot pairs an input part with a finite frame word. Successful observations
  retain the entire restricted pair of result and final part. The other fields
  record faults, finite divergence, and finite and infinite coverage.
  Only nonempty words can be observed. A fault excludes the other fields.
* `Metadata` expresses start, prefix closure and inclusion of divergence
  in coverage. `accepts` checks fit, inclusion of exits in coverage and infinite
  extension. `copies` closes exits under initial waiting and finite extension.
  Each of the three sets **at each input part** has cardinality at most `|K|`.
  An exit counts its word as well as its restricted outcome.
* `Compatibility.after` tests a frame against the restricted final part.
  This fixes the interpretation of fit under a binder. The result value
  is forgotten under restriction. In particular extension cannot inspect
  the returned value. Legality is required at every renaming. Equivariant
  frame rules are the intended specialization.
* `fixed = true` implements individual equivariance as written in §2.
  [`Frames.fixed_iff`](../../../Silmaril/SSA/NominalResumptions/Names.lean)
  reduces legality to invariance and the frame laws. With `false`, the
  whole family may have finite support. Infinite frame words may individually
  have infinite support. The [node functor](../../../Silmaril/SSA/NominalResumptions/Nodes.lean)
  uses the supported polynomial of the pinned thread signature. Fork includes
  all name-indexed parent continuations and the child continuation.

## Size, accessibility and finality

[`Early.Code`](../../../Silmaril/SSA/NominalResumptions/Bound.lean)
bounds observations of a given action tree independently of its result type.
It contains finite and infinite frame words. For a successful exit it records
a finite word, finite set of private names, final part and finite
action-response path. [`run_mem`, `bounded_leafExits`](../../../Silmaril/SSA/NominalResumptions/Runs.lean)
use the pinned machine exit relation and uniqueness of the label at a tree
path. The proof bounds **projected** observations, even when auxiliary
environment states vary. It neither stores those states nor bounds arbitrary
named environments. Infinite coverage need not be countable.

[`Frames.rank_suffices`](../../../Silmaril/SSA/NominalResumptions/Rank.lean)
works at any regular cardinal strictly above the size of the disjoint
union of finite permutations, parts, K and the total response family.
A regular successor always suffices. Representatives of restricted outcomes
supply a small family of values. Closing under permutations yields a small
invariant subobject. Injections reflect name restriction and the frame laws,
so the representatives need no equivariant choice. The
[filtered colimit proof](../../../Silmaril/SSA/NominalResumptions/Accessible.lean)
lifts the equivariance equations of a small input to one stage and resolves
all its collisions at one stage. `locallyFinitelyPresentable` specializes
[the nominal slice theorem](ssa-heap-accessible.md) to a singleton.

[`accessible_hasTerminal`](../../../Silmaril/SSA/NominalResumptions/Terminal.lean)
proves the existence argument of §3 for **any** accessible endofunctor
on this nominal category. It requires neither a bound on exits nor
preservation of injections once accessibility is established.

* At the functor's regular rank, local finite presentability gives a
  small family of presentable generators. A supported tuple of names
  represents each initial state. The map from the tuple factors through
  a generator. Presentability and preservation of the filtered colimit
  then factor each successive transition through the functor applied to
  another generator.
* The coproduct of a countable chain of such generators carries a
  coalgebra. The index type of **all** these chains and their transition
  maps is small. [`exists_cover`](../../../Silmaril/SSA/NominalResumptions/Terminal.lean)
  says every state is the image of one of these models. This does not
  require the models or the individual transitions to be countable.
* `CoalgebraCover.hasTerminal` takes the equivalence generated by pairs
  of states mapping to the same state of a common coalgebra. Only the
  relation quantifies over the large category. The quotient of the
  small family is nominal, and the one-step map descends. The universal
  map takes each state to the class of any representative. On the
  quotient it is the identity, which gives uniqueness.

[`Encoding.hasTerminal`](../../../Silmaril/SSA/NominalResumptions/Final.lean)
turns a natural injective encoding into a small heterogeneous profile
into terminality in Mathlib's category of coalgebras. A legal orbit of
observations must be read from one element of the functor. This retains
correlations among the tests. [`Frames.display`](../../../Silmaril/SSA/NominalResumptions/Existence.lean)
uses one test per slot and one per possible metadata value. It reuses
`ResumptionModel.exists_final`, independently of the accessibility proof.
It does not use one environment as a proxy for all environments.

### Removing the bound

The note invokes the powerset obstruction on sets. There is a direct
nominal obstruction for the early functor, without auxiliary
environments. [`Early.unrestricted`](../../../Silmaril/SSA/NominalResumptions/Unrestricted.lean)
takes the union of the bounded carriers. `Early.allCodes_iff` shows
that this allows a bound as large as the entire space of words and
events at each result type.

Assume a part fixed by all renamings fits every frame, both initially
and as the final part under the empty binder (`Early.Neutral`).
A singleton part space with trivial compatibility suffices. At that
part, admit all nonempty finite words and all infinite words. Use
any invariant subset of results as the possible exits on each finite
word. The singleton word recovers the subset. Now take join nodes
over **all** atom names, with constant continuation in a chosen subset
of invariant states. The families so obtained are themselves invariant.
They work for either naming convention, even with no formula annotations
and no return values.

[`Early.layerChoices`](../../../Silmaril/SSA/NominalResumptions/Cantor.lean)
thus injects the powerset of the invariant states into the invariant
elements of a single layer. A terminal coalgebra would give an
equivariant isomorphism by Lambek's lemma, contradicting Cantor's
theorem. Under the same hypothesis the following conclusions hold.

* `Early.unrestricted_no_final` excludes terminality.
* `Early.unrestricted_layer_not_accessible` and
  `Early.unrestricted_not_accessible` exclude accessibility for
  the layer and the base respectively.
* `Early.no_uniform_bound` excludes any fixed bound covering every
  legal family at every result object. `Early.Code` above bounds the
  observations projected from trees, a smaller collection.

## Why the monad premise fails

[`no_bounded_base`](../../../Silmaril/SSA/NominalResumptions/Obstruction.lean)
uses [the one-frame counterexample](../../../Silmaril/SSA/SegmentCoverage/Thms.lean).
Finite-only coverage satisfies the four conditions and the countable bound.
Return can wait through the unique infinite sequence. Sequencing retains
that observation even with a constant finite-only continuation, violating
left unit. No carrier satisfying left unit can even surject onto these
bounded observations while realizing the given return and sequencing.

There is a separate issue with individual equivariance.
`Frames.atom_constant` forces every equivariant map from atoms to fixed
families to be constant. `emptyRestriction_injective` shows that returning
a free atom can distinguish atoms. Finite support allows such parameters
but leaves the one-frame obstruction intact.

The [later wait-fixed segments and thread quotient](ssa-resumption-model.md)
have different observations and hypotheses. In particular `no_uniform_wait_bound`
uses auxiliary states retained in the observations. Neither the image theorem
for separating tests nor `segment_final` for one named environment identifies
the quotient with the coalgebra proved terminal here.

### The claim about strength

For the individually invariant reading of §2,
[`Early.base_no_pairing`, `Early.resumption_no_pairing`](../../../Silmaril/SSA/NominalResumptions/Strength.lean)
refute the assertion of cartesian strength in §§2–3 **for any choice of
monad operations**. These results require at least one input part. They
hold for every bound, even an empty bound, and up to equivariant
isomorphism of carriers.

* Take two different atoms `a` and `b`. If their returns are equal, the
  strength equation on pure inputs identifies the returns of `(a, a)`
  and `(a, b)`. Equality of atoms is an equivariant test. It selects
  between any two invariant computation values. Naturality of the
  monad unit and left unit recover the selected value after the test.
  Hence two distinct such values force the unit to distinguish atoms
  (`injective_atom_unit`).
* The all-fault family and the family with no faults or observations
  are invariant and distinct. Yet every equivariant map from atoms to
  individually invariant families is constant. By Lambek's lemma the
  terminal resumption at the atoms is isomorphic to one such layer, so
  the same contradiction applies there.

[`PairsAtoms`](../../../Silmaril/SSA/NominalResumptions/Pairing.lean)
asks for just the unit equation of strength at the cartesian product of
atoms. Even a function without equivariance cannot satisfy it here. The
argument uses the diagonal pair, so it does not apply to a product
restricted to fresh pairs. It also does not rule out a strong monad
with finitely supported families and corrected operations.

## The corrected coproduct

Let `N = nodes Fml` and let `T` be a complete Elgot monad on the nominal
sets above. Suppose `Y ↦ T (X + N Y)` has a final coalgebra for every `X`.
Its resumption monad is the coproduct of `T` and `free Fml` in `Total A`.
Arrows are natural monad morphisms preserving the chosen iteration.

1. [`hyperextensive`, `initialPartiality`](../../../Silmaril/SSA/NominalResumptions/Extensive.lean)
   give an initial complete Elgot monad, `X ↦ X + 1`. Nominal coproducts
   partition the carrier into invariant summands. Pullbacks give the
   induced partition. An invariant complement supplies the remaining
   summand of a disjoint union of injections.
2. [`parameterIso`, `Display.resumptions`](../../../Silmaril/SSA/NominalResumptions/Layer.lean)
   discharge the finality hypothesis for a bounded display. Splitting
   a supported head into a return or an operation preserves support.
   The resulting isomorphism is natural in the continuations. A lawful
   base mapping naturally and injectively into the bounded frame
   families inherits their display by `Display.pull`.
   Independently, [`parameter_accessible`, `accessibleResumptions`](../../../Silmaril/SSA/NominalResumptions/AccessibleExtension.lean)
   apply to any accessible base, by composition and transport along
   `parameterIso`. Either construction can be used with `coproduct`.
3. [`partialityDisplay`, `freeOn`](../../../Silmaril/SSA/NominalResumptions/Extension.lean)
   apply this criterion to partiality itself. One test distinguishes
   divergence from a return under the empty binder. This constructs
   the free complete Elgot monad on `N`, with carrier
   `ν Y. (X + N Y) + 1`. The theorem allows any natural interpretation
   of `N` in a complete Elgot target. It needs no bound on that target.
4. [`coproduct`, `desc_unique`](../../../Silmaril/SSA/NominalResumptions/Coproduct.lean)
   give a Mathlib colimit and the equivalent unique factorization.
   `embed_out` and `step_out` describe one observation of a base
   computation and a suspension. `generator_insertNodes` determines the
   map from the free monad. The proof uses [Levy and Goncharov, CALCO
   2019, Article 13](../../projects/logic/calco2019.md), in particular
   `Maybe.resumption_freeOn` and `Exception.freeExtension_total`.

The coproduct here imposes no tensorial strength condition on objects
or maps. Naturality for equivariant maps alone does not provide the
argument by arbitrary elements used for strength on sets. This theorem
does not assert the additional strength claim of §3 or provide a lawful
sequencing operation on the full early carrier.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.NominalResumptions.Thms +Silmaril.Proofs.SSA.NominalResumptions.Regression
make check CHECK_TARGETS="+Silmaril.SSA.NominalResumptions.Thms +Silmaril.Proofs.SSA.NominalResumptions.Regression"
lake env leanchecker --fresh Silmaril.Proofs.SSA.NominalResumptions.Regression
```

```lean
module
import Silmaril.SSA.NominalResumptions.Thms

open Silmaril.SSA.HeapSlice Silmaril.SSA.NominalResumptions
open CategoryTheory Limits

variable {A : Type} [DecidableEq A] [Infinite A] (H Fml X : NomSet A)
  (fit : Early.Compatibility H) (S : SSA.ActSig.{0})

example : ((Early.frames fit (Early.Code A H S) true).layer Fml X).IsAccessible.{0} :=
  (Early.accessible fit _ true).2 Fml X

example : HasTerminal
    (Endofunctor.Coalgebra ((Early.frames fit (Early.Code A H S) false).layer Fml X)) :=
  Early.final fit _ false Fml X

example (T : Total A) (j : T.obj.monad.toFunctor ⟶ (Early.frames fit ℕ false).functor)
    (inj : ∀ Y, Function.Injective (j.app Y)) : HasBinaryCoproduct T (free Fml) :=
  ((Early.frames fit ℕ false).display.pull j inj).hasBinaryCoproduct Fml

noncomputable example (T : Total A) (d : Display T.obj.monad.toFunctor) :
    IsColimit (BinaryCofan.mk (embed (d.resumptions Fml)) (insertNodes (d.resumptions Fml))) :=
  coproduct (d.resumptions Fml)

example : HasBinaryCoproduct (partiality ℕ) (free (one ℕ)) :=
  (partialityDisplay ℕ).hasBinaryCoproduct (one ℕ)

example (K : Type) (fixed : Bool) :
    HasTerminal (Endofunctor.Coalgebra ((Early.frames fit K fixed).layer Fml X)) :=
  haveI := (Early.accessible fit K fixed).2 Fml X
  accessible_hasTerminal _

example (T : Total A) [T.obj.monad.toFunctor.IsAccessible.{0}] :
    HasBinaryCoproduct T (free Fml) :=
  accessible_hasBinaryCoproduct Fml T

example (K : Type) (h : H) (M : CategoryTheory.Monad (NomSet A))
    (e : M.toFunctor ≅ (Early.frames fit K true).functor) : ¬ PairsAtoms A M :=
  Early.base_no_pairing M fit K h e

example (h : H) (K : Type) (M : CategoryTheory.Monad (NomSet A))
    (C : Endofunctor.Coalgebra ((Early.frames fit K true).layer Fml (atoms A)))
    (c : IsTerminal C) (e : M.obj (atoms A) ≅ C.V) : ¬ PairsAtoms A M :=
  Early.resumption_no_pairing M fit K h Fml C c e

example {p : H} (hp : Early.Neutral fit p) (fixed : Bool) :
    ¬ HasTerminal (Endofunctor.Coalgebra (heads Fml X ⋙ Early.unrestricted fit fixed)) :=
  Early.unrestricted_no_final hp fixed Fml X

example (fixed : Bool) :
    ¬ (Early.unrestricted (H := one ℕ) ⟨fun _ _ => True, fun _ _ => True⟩ fixed).IsAccessible.{0} :=
  Early.unrestricted_not_accessible (p := ()) ⟨fun _ => rfl, fun _ => trivial, fun _ => trivial⟩ fixed
```
