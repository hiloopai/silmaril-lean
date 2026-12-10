# From Lem assertions to HOL sequents

Import [`Silmaril.Logic.Lem.ToHOL.Thms`](../../../Silmaril/Logic/Lem/ToHOL/Thms.lean)
to compile a typed [Lem core](lem-core.md) term or sentence. The output uses
the [HOL Light kernel, standard models and shallow Lean embedding](../logic-hol.md).
`Lem.Core.ToHOL` remains the interface to sorted HOL.

## Compile one assertion

For `p : Core.Sentence F`, `ToHOL.sequent p` is a checked sequent with
empty hypotheses over `(layout p.body).sign`. `sentence p` packages it with
the layout and its linkage to `F`. The executable translation takes no model.

```lean
module

public import Silmaril.Logic.Lem.ToHOL.Thms

open Silmaril.Logic.Lem

example {F : Core.Fragment} (M : Core.Interpretation F) (p : Core.Sentence F) :
    (∀ δ, (ToHOL.sequent p).shallow ((ToHOL.binding p.body).model M.terms δ)) ↔
      p.holds M :=
  forall_congr' fun δ => (ToHOL.represents_term p.body).shallow_iff (ToHOL.fits p.body) M.terms δ
```

[The compiler](../../../Silmaril/Logic/Lem/ToHOL/Defs.lean) allocates a fresh
constant slot per occurrence. It works even if the fragment is infinite or
symbol equality is undecidable. The binding records the resolved identity
and **all** type arguments. Fragment maps rename the binding and preserve
the layout and emitted syntax, even when several symbols become one.

| Lem | HOL Light |
| --- | --- |
| Boolean, natural number, arrow | `bool`, `ind`, full function space |
| Parameter, list, product, saturated nominal family | One nullary operator per distinct monotype in the type table |
| Explicit rank-one global instance | Ground user constant, with no remaining schematic arguments |
| Original term context | Distinct typed free names, universally quantified by sequent satisfaction |
| Lambda and application | Locally nameless binder and application, with the innermost binder at index zero |

[`ty_inj`](../../../Silmaril/Logic/Lem/ToHOL/Types/Thms.lean) preserves the
distinctions between covered types, including nominal heads and numeric
arguments. The binding supplies the meanings of ground operators and
constants. The bare signature imposes no datatype equations.

## What the model supplies

A Lem interpretation assigns meanings to nominal families and one definition
to each declared global at every pointed argument assignment. For each
assignment `δ`, [`Binding.model`](../../../Silmaril/Logic/Lem/ToHOL/Model/Defs.lean)
builds an ordinary HOL model in the small universe. Its carriers are nonempty.
Boolean and natural values are lifted. A function decodes its input and
encodes its output. Each opaque type keeps its Lem carrier. Full function
spaces make these conversions invertible.

The [open-term theorem](../../../Silmaril/Logic/Lem/ToHOL/Terms/Thms.lean)
holds at every HOL type, free and bound valuation. `checked_denote` identifies
the Lean value of the emitted syntax. `Represents.sorted_iff` gives agreement
with sorted evaluation on the Lem image. `pull_onto` supplies a HOL free
valuation for every source environment. Classical choice fills unused free
names and underlies HOL denotation. The compiler emits no choice operator.

A Lem definition may inspect a point even when the instance's result type
does not mention that parameter. HOL type valuations retain only the carrier
and a proof of nonemptiness. Varying the **model** with `δ` preserves
this information without assuming parametricity.

## Validate an independently supplied HOL model

Fix a binding `b`, a source model `M`, a pointed assignment `δ` and a
standard HOL model `N` of the layout's signature. A
[`Representation b M δ N`](../../../Silmaril/Logic/Lem/ToHOL/Representation/Defs.lean)
supplies, at each HOL type valuation,

* a bijection for each covered monotype, possibly into a larger universe,
* the usual Boolean lift and agreement with application,
* the encoded value of each linked ground constant.

`Representation.ofAtoms` builds the bijections and the Boolean and
application proofs from conversions for the operator table. Check the
remaining slots with `HOLLight.ConstEval.user`. The inverse on function
inputs handles binders, and surjectivity of `Representation.pull` at
empty bound context accounts for every source valuation. This gives
`denote`, `sorted_iff`, `sat_iff` and `shallow_iff` by the same structural
proof used for the canonical model.

For terms of the same type and context, `Equation.sequent p q` puts both
terms in one table and compares them by HOL equality. The packaged
`equation p q` commutes with fragment maps. It holds exactly when the
terms agree at every assignment and environment. Use
`Represents.equation` and `Representation.equation_iff` for a custom
shared binding. These results include function equality.

The [pair example](../../../Silmaril/Logic/Lem/ToHOL/Representation/Examples.lean)
stores `Nat × Bool` as a lifted `Bool × Nat`. The target constructor
reverses its arguments and its first projection implements Lem's second.
The equation `snd (pair i v) = v` holds at all free valuations. Another
source model returns default values for those declarations and refutes the
law. This prevents imposing the law on every bare source interpretation.

```lean
module

public import Silmaril.Logic.Lem.ToHOL.Representation.Examples

open Silmaril.Logic.Lem.ToHOL.Examples.Swapped
open Silmaril.Logic.Institution.Metatheory.HOL (sat_iff_shallow)

example : law.shallow model.{1} :=
  (sat_iff_shallow _ _).mp projection

example : ¬ b.Realizable.{1} ∅ {law} := projection_needs_laws
```

## Which consequences transfer?

* `lower` is a model-expansive comorphism from `Core.institution` to
  `ToHOL.institution`. The latter admits arbitrary HOL sequents tagged by
  a layout and binding. A model indexes the entire family by **one** Lem
  interpretation. Satisfaction tests the HOL sequent at every assignment.
  `entails_iff` preserves and reflects consequence for arbitrary sets of
  Lem premises, including different parameter counts and contexts.
* A [HOL derivation at a common binding](../../../Silmaril/Logic/Lem/ToHOL/Sequents/Thms.lean)
  gives Lem consequence by `Represents.entails_of_derivable`. Each used
  premise needs a `LinkedPremise` certificate for a source assertion.
  Premises may have different term contexts. Their type parameter count and
  binding must match the conclusion. A bare prefix extension is also allowed
  by `entails_of_derivable_extension`. For extra assumptions, use
  `entails_of_derivable_with`. Its `Binding.Realizable` premise requires that
  every source model of the premises, at each assignment, have a representing
  HOL model satisfying **all** the extra assumptions together. The model can
  vary with the assignment. No natural choice of witnesses is required.
* `entails_of_proves` sends a sorted HOL proof with a shared term context to
  induced semantic consequence between the universally closed assertions.
  Kernel proof reconstruction and completeness are open.

Use `makeLayout` with a common list of local types and global instances.
Check the initial context with `Fits.empty`. For `emit`, `represents_emit`
requires coverage of lambda domains and a correct lookup for each global
occurrence. With decidable instance equality, `represents_shared` uses the
first matching slot. The structural relation also validates hand-built terms.

The [examples](../../../Silmaril/Logic/Lem/ToHOL/Examples.lean) type-check
nested polymorphic length calls, distinguish sized vectors, detect a change
of point on the same carrier, and borrow a kernel beta conversion. They
also link two slots to the same global. All induced models agree on the
slots. An unrestricted HOL model sets the first to true and the second
to false. Thus consequence in the induced family can fail in the bare HOL
room. The [graph](../../../Silmaril/LogicGraph/Consequence/Lem/Defs.lean)
records the expansive comorphism into the family and this failure of
reflection for the specialization of all-model HOL consequence.

## Recursive equations

Import [`ToHOL.Recursive.Thms`](../../../Silmaril/Logic/Lem/ToHOL/Recursive/Thms.lean)
to lower the clauses of a [typed recursive group](lem-recursion.md).
Each clause has its own HOL sequent. With the generated tests and patterns
interpreted by `builtinModel`, satisfaction of all these equations is
equivalent to `Group.Valid`. This characterization supplies no solution
by itself.

To preserve and reflect consequence between **old** assertions after adding
the equations, `Recursive.entails_iff_of_expansion` requires a valid
expansion of every old model of the premises. `Recursive.entails_iff` obtains
these expansions from totality at every assignment. Only the witnesses
for reflection need the intended generated primitives. The forward direction
uses reduct and works for arbitrary interpretations of the new symbols.

The [examples](../../../Silmaril/Logic/Lem/ToHOL/Recursive/Examples.lean)
cover a structurally recursive polymorphic group, Ackermann's function, a
diverging tail loop with multiple solutions and a successor loop with none
over the intended data model. Validity of equations alone does not certify
operational termination or identify the least partial interpretation.

## Connect a different target

1. Supply a [`Targets.Family`](../../../Silmaril/Logic/Lem/Targets/Defs.lean)
   of rooms, bindings with functorial renaming, and an induced model at each
   assignment that commutes with reduct. The layout can depend on the
   parameter count. Component rooms may have different model universes
   from the source institution.
2. Prove constructor-level value agreement for the target representation.
   [`validateAt`](../../../Silmaril/Logic/Lem/Targets/Thms.lean) uses a
   surjective pullback of environments, a truth-preserving and reflecting
   Boolean encoding, and the room's reading at those environments.
   Quantify over assignments and prove translation naturality to use
   `Family.lower`.
3. `Family.specialize` sends all-model list consequence to the induced room.
   For reflection, `entails_at_iff` accepts `CoversTheories`. For each
   component model, one induced family's common theory must equal its
   theory. Realizing every constant family suffices. Occurrence of each
   model at some single assignment alone does not ensure that the other
   assignments satisfy the premises.
4. To compose with a corridor out of each component, `Family.post` takes
   expansions whose reduct recovers each induced model. Use the existing
   `Comorphism.ModelExpansive.comp` and `Comorphism.entails_iff` to borrow
   through the composite. The following client adds one fresh symbol.

```lean
module

public import Silmaril.Logic.Lem.ToHOL.Thms

open Silmaril.Logic.Lem.ToHOL
open Silmaril.Logic.Institution.Metatheory (HolSig)
open Silmaril.Logic.Institution.Metatheory.HOL (room corridor Model.expand Model.reduct_expand)
open CategoryTheory (Discrete)
open Silmaril.Inst (Comorphism)

-- Append one unconstrained Boolean constant to every specialization.
def larger {n : Nat} (l : Layout n) : HolSig :=
  ⟨{ l.sig with consts := l.sig.consts ++ [⟨0, .bool⟩] }⟩

theorem incl {n : Nat} (l : Layout n) : l.sign ≤ larger l :=
  ⟨List.prefix_refl _, ⟨_, rfl⟩⟩

def rooms {n : Nat} (l : Layout n) := room.{0} (larger l)
noncomputable def liftModel {n : Nat} (l : Layout n) (M : (family.room l).Mod) :
    (rooms l).Mod := Discrete.mk (Model.expand (incl l) M.as)

theorem back {n : Nat} {F : Silmaril.Logic.Lem.Core.Fragment} {l : Layout n}
    (b : Binding F l) M δ :
    (corridor (incl l)).mod.obj (liftModel l (family.induce b M δ)) = family.induce b M δ :=
  congrArg Discrete.mk (Model.reduct_expand (incl l) (family.induce b M δ).as)

noncomputable def along := family.post rooms liftModel (fun l => corridor (incl l)) back

theorem composed : (Comorphism.comp lower along).ModelExpansive :=
  Comorphism.ModelExpansive.comp lower_modelExpansive (family.post_modelExpansive _ _ _ back)
```

If the corridor reduct changes the representation, use
[`ToHOL.lowerVia`](../../../Silmaril/Logic/Lem/ToHOL/Thms.lean). Supply the
destination family, layout map, natural binding map and component corridors.
For each compiled binding, source interpretation and assignment, show that
the reduct of the destination's induced model admits a `Representation`.
This suffices for an expansive comorphism from **Lem** and hence exact
consequence on translated assertions. A change of carrier need not commute
with Hilbert choice, so this argument gives no map preserving satisfaction
of arbitrary HOL sequents.

The [HOL4 client](../../../Silmaril/Logic/HOL4/FromLem/Family/Thms.lean)
uses `Targets.Family` with its own direct compiler and postcomposes into
sorted HOL. [Source linking](lem-elaboration.md) and
[definition elimination](lem-directives.md) have separate certificates
upstream of the typed core. This target does not certify external prover
implementations or arbitrary datatype and theory axioms.

```sh
lake build --wfail +Silmaril.Logic.Lem.ToHOL.Examples +Silmaril.Logic.Lem.ToHOL.Recursive.Examples
make check CHECK_TARGETS='+Silmaril.Logic.Lem.ToHOL.Recursive.Examples +Silmaril.LogicGraph.Consequence.Coverage.Defs'
```
