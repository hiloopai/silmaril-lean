# Freyd categories as actions and as symmetric premonoidal categories

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`, `notes/proofs.md` §§1.3–1.4, 1.7.
The introduction to [`lean/SSA/Cat/Freyd.lean`](../../../Silmaril/SSA/Krishnaswami/Cat/Freyd/Thms.lean#L15-L17)
states the background equivalence. Krishnaswami proves the
[action–indexed equivalence](../../../Silmaril/SSA/Krishnaswami/Cat/FreydEquiv/Thms.lean)
over a fixed base. Silmaril's
[forward construction](../../../Silmaril/SSA/SequentialFoundations/Action/Thms.lean)
makes a symmetric premonoidal category out of the action, with identity
comparison maps. The inverse, exact criterion, and comparison proofs below
are new Silmaril work. They leave the pinned definitions and proofs unchanged.

## Which native models come from actions?

Fix a cartesian value category V with symmetry and Krishnaswami's
`SSA.Distributive V` (chosen stable sums). The native `FreydCategory J`
has a symmetric premonoidal computation category C and a pure functor
`J : V ⥤ C` bijective on objects. Its pure images are central. Write
`T R A : J R ⊗ J A ≅ J (R ⊗ A)` for its **chosen** tensor comparison.
Composition below is in execution order.

[**`representable_iff`**](../../../Silmaril/SSA/FreydAction/RoundTrip.lean)
says that an action model with a comparison over V exists exactly when

1. Each `(T R S).hom` is central. It exchanges with every computation in
   either tensor slot.
2. J preserves finite coproducts.

For `DistributiveFreydCategory J` the second condition is built in.
[`nativeBase` and `distributive_iff`](../../../Silmaril/SSA/FreydAction/Base.lean)
use the native choices on V locally. There is no requirement that J be
faithful on pure arrows or that arbitrary effects commute.

### Why the comparisons matter

[`ofNative J`](../../../Silmaril/SSA/FreydAction/Model.lean) takes **all**
arrows from `J A` to `J B` as computations. Its action is

```text
act J R f = (T R A).inv ≫ J R ◁ f ≫ (T R B).hom
```

Functoriality, agreement with pure maps, and naturality in the parameter
hold for every native Freyd structure. The
[coherence tests](../../../Silmaril/SSA/FreydAction/Coherence.lean)
explain the extra condition.

* `assoc_square` cancels the isomorphisms around the action associativity
  diagram. The remaining square exchanges `(T R S).hom` with the particular
  arrow `f`. Symmetry supplies the second slot and object surjectivity
  reaches every arrow. Hence `act_assoc_iff R S` tests centrality exactly.
* `act_unit_iff` tests centrality of the unit comparison.
  `centralUnit_of_tensor` derives it from tensor centrality by applying
  left unitality at a preimage of the computation unit and cancelling the
  right unitor.
* `imageColimit` and `imageInitial` transport the universal properties of
  the chosen value injections and zero. `image_desc` relates copairing to
  the selected coproduct in C through `imageSumIso`. No equality of the
  two coproduct objects is assumed.

## What comes back?

The public namespace is `SSA.FreydAction`. A `Representation J F` consists
of hom-set bijections preserving composition, pure maps and the transported
action. All the following consequences are proved.

| Round trip or comparison | Result |
|---|---|
| Action → native → action | `roundTrip_eq` proves equality of the complete `SSA.Freyd` records, including copairing. `indexedRoundTrip` recovers the entire indexed record. |
| Native → action → native | `ofNativeRepresentation J` uses identity hom bijections. Its [`isomorphism`](../../../Silmaril/SSA/FreydAction/Comparison.lean) has inverse functors with both composites equal to identity. `overBase` and `inverseOverBase_eq` commute with the pure inclusions by equality. `nativeEquivalence` exposes the natural unit and counit. |
| Tensor, unit, symmetry | [`Representation`](../../../Silmaril/SSA/FreydAction/RoundTrip.lean) uses J's original comparison isomorphisms. Naturality holds separately for **all** computations in each slot. The associator, both unitors, braiding and copairing commute with the comparison. |
| Evaluation order | [`leftTensor_map`, `rightTensor_map`, `exchange_iff`, `central_iff`](../../../Silmaril/SSA/FreydAction/Center.lean) distinguish the two orders and reflect exchange and centrality. The natural unit and counit have central components. |
| Model isomorphisms | [`comparisonEquiv J F`](../../../Silmaril/SSA/FreydAction/Indexed.lean) bijects comparison data with Krishnaswami's `IndexedFreyd.Equiv` between `F.toIndexed` and `(ofNative J).toIndexed`. The inverse recovers composition and action from bind. |
| Native SSA operations | [`act_eq_retainLeft`, `bind_eq`, `bind_case_eq`](../../../Silmaril/SSA/FreydAction/Context.lean) identify context retention, sequencing and the complete contextual case. For case, `nativeBase` identifies the distributor and the split of the image coproduct. |

## Limits

The native class permits noncentral comparisons. Two
[checked obstructions](../../../Silmaril/SSA/FreydAction/Obstructions.lean)
delimit the result.

* `not_all_distributive_representable` refutes the unrestricted converse
  even in the distributive class, via the
  [writer counterexample to closed let-η](../../../Silmaril/SSA/Isotope/LetIter/Counterexample/Thms.lean).
* `not_all_centralUnit_associative` refutes action associativity for plain
  Freyd models with central unit, even for two equal parameters, via the
  [transported diagonal counterexample](../../../Silmaril/SSA/Isotope/LetIter/Counterexample/Diagonal/Thms.lean).
  This second result does not assert distributivity of the counterexample.

These tests concern the given choices. They do not rule out replacing a
noncentral comparison by a different one. The category isomorphism is
strict on composition and identity. Tensor and unit objects are compared
by isomorphism. The result is over one value category and concerns ordinary
Freyd models. It does not compare independently chosen iteration operators,
linear structure or institutions over varying bases.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.FreydAction.Thms +Silmaril.Proofs.SSA.FreydAction.Regression
make check CHECK_TARGETS="+Silmaril.SSA.FreydAction.Thms +Silmaril.Proofs.SSA.FreydAction.Regression"
lake env leanchecker --fresh Silmaril.Proofs.SSA.FreydAction.Regression
```

The [clients](../../../Silmaril/Proofs/SSA/FreydAction/Regression.lean)
include Krishnaswami's relational model, arbitrary canonical Kleisli
inclusions of strong monads and native case analysis. Here is a standalone
client using the public header.

```lean
module
import Silmaril.SSA.FreydAction.Thms

open SSA SSA.FreydAction CategoryTheory Limits
open SSA.SequentialFoundations (includePure)
universe u v s w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  [SymmetricCategory V] [SSA.Distributive V]

example (F : Freyd.{w} V) : roundTrip F = F := roundTrip_eq F

variable {C : Type s} [Category.{w} C]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  (J : V ⥤ C) [FreydCategory J] [CentralTensor J] [PreservesFiniteCoproducts J]

example : J ⋙ (nativeEquivalence J).inverse = includePure (ofNative J) :=
  (ofNativeRepresentation J).inverseOverBase_eq
```
