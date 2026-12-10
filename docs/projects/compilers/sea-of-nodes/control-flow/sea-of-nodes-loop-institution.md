# The Sea of Nodes single-loop institution

`Silmaril.SSA.SeaOfNodes.Loop.Institution.inst` uses the repository's
`Sign ⥤ Room` interface. It shares the diamond's fixed data-sort alphabet,
typed primitive opcode maps, and contravariant reduct on discrete models.
A reduct keeps the carriers and interprets a source opcode by its image.
The sentence map relabels the preheader and header producers while
preserving every wire and both incoming Phi columns.
[Loop institution](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Institution/Thms.lean) ·
[Diamond signature and reduct](sea-of-nodes-diamond-institution.md)

A partial equation compares two loops with the same ordered input sorts
and result sort. At each input, two finite returns must have the same
result. Two divergences agree, and a return on only one side falsifies the
equation. To require a finite return on every input, use
`Sentence.terminates`. The two characterizations
`Equation.holds_iff_returns` and `terminates_holds_iff_returns` use the
native, unbounded finite return relation.
[Native loop semantics](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Thms.lean)

The proof of `denote_mapGraph` shows that the relabelled graph in the target
model and the original graph in its reduct have the same initial latch and
total header step. They therefore have the same exact partial denotation,
including its domain. `Sentence.satisfaction` uses this equality for both
sentence forms.

```lean
module
import Silmaril.SSA.SeaOfNodes.Loop.Institution.Thms

namespace Silmaril.SSA.SeaOfNodes.Loop.Institution

open CategoryTheory
open Diamond (Model)
open Diamond.Institution (Signature reduct)

example {P Q : Signature.{0, 0} Unit} (h : P ⟶ Q)
    (s : Sentence P) (m : Model.{0, 0, 0} Q.op) :
    (s.map h).Holds m ↔ s.Holds (reduct h m) :=
  s.satisfaction h m

end Silmaril.SSA.SeaOfNodes.Loop.Institution
```

The checked example latches a natural number and tests `nonzero` on that
latch. A taken backedge resets the latch to zero. Starting from 4, it
takes one backedge and returns 0. Relabelling `nonzero` to the distinct
unary opcode `alwaysTrue` forces a backedge from every latch. The
invariant proof excludes every finite return. In the same model, the
equation comparing the two variants fails before relabelling and holds
after it, while the termination assertion goes from true to false.
[Complete Lean example](../../../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/Institution/Regression.lean)

The profile is a single pure loop with a header test and simultaneous
Phi latching. Primitive operations are total. The institution describes
source return values and termination for this profile.
[Source profile](https://github.com/hiloopai/silmaril-lean/pull/3192)

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SeaOfNodes.Loop.Institution.Thms +Silmaril.Proofs.SSA.SeaOfNodes.Loop.Institution.Regression'
SILMARIL_REPLAY_MODULE=Silmaril.SSA.SeaOfNodes.Loop.Institution.Thms \
  lake env lean tools/compiler-explorer/Replay.lean
```

## Numbered RVSDG θ runtime reduct

The pure single-loop lowering uses one θ with the original inputs followed
by the current latch tuple. Its target model uses the fixed value sorts,
Boolean predicates and empty state alphabet. The routing law preserves the
original captures on feedback, installs the next latch tuple on restart,
and keeps the current carrier on exit. The readback law evaluates the stored
header on that stopped carrier and reads the chosen result wire.
[Lowering](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Theta/Defs.lean) ·
[Target model laws](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Theta/Institution/Admissible/Defs.lean)

`Admissible.Model.extract` projects the single output of each pure opcode.
`Model.extract_reduct` shows that extraction commutes with the actual RVSDG
opcode reduct, including when the map relabels the table stored by readback.
`Admissible.satisfaction_map` preserves and reflects native partial equations
and termination through that square, using the existing numbered RVSDG
runtime observation. The regression extends a Boolean dialect and compares
a loop that can take a backedge with a loop that exits immediately. Both return
the complement of the original capture. Mapping the latch update to the
extension's `keep` opcode falsifies the equation on `true`.
[Public theorems](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Theta/Institution/Admissible/Thms.lean) ·
[Regression](../../../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/Theta/Institution/Admissible/Regression.lean)

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Thms +Silmaril.Proofs.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Regression'
```

## MLIR CF and numbered θ satisfaction under relabelling

`CFTheta.satisfaction_map` compares the two target sentences along a typed
map `f : S ⟶ T` of CF-realized signatures over `Width`. The CF side relabels
the admitted source sentence and lowers it through `T`'s realization. The θ
side translates the original sentence and relabels its numbered graph,
including the producer table stored by readback. Both sides use their existing
partial observation semantics.
[Public comparison](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Institution/CFTheta/Thms.lean)

The CF target uses the fixed evaluator of the embedded Basic CFG. Its
native model at `T` is the reduct of the concrete word model along `T`'s
realization. The θ target can be any runtime satisfying the local routing and
readback laws whose extracted primitive model equals that native model at
`T`. `CFTheta.extract_reduct` derives agreement at `S` by reducing both
models along `f.left`. On the θ side it uses extraction from the actual RVSDG
opcode reduct. On the CF side the two successive native reducts compose to
the reduct along `S`'s realization.
[CF institution](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Institution/Thms.lean) ·
[RVSDG extraction](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Theta/Institution/Admissible/Thms.lean)

The comparison covers partial equations and universal termination for pure
single loops with ordered word captures, one word latch and one word result.
It uses exact partial denotations with unbounded finite-return witnesses.
The i8 regression swaps two distinct zero-producing opcodes. It transfers
an equation between a one-backedge loop and an immediate exit, and reflects
failure of universal termination for a loop that feeds its latch back unchanged.
[Regression](../../../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/Institution/CFTheta/Regression.lean)

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta.Thms +Silmaril.Proofs.SSA.SeaOfNodes.Loop.Institution.CFTheta.Regression'
```

## Explicit SSA Φ satisfaction under relabelling

The explicit Φ translation realizes the typed opcodes and reads both incoming
columns from the emitted CF loop. At runtime, `Bank.Phi.Rows.run` reads the
column selected by the predecessor occurrence. The return observation fixes
the input and returned word and quantifies over finite block fuel. Partial
equations compare these observations for every input and word. Universal
termination requires a finite return on every input.
[Φ translation and observations](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Defs.lean) ·
[Φ runner](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Execution/Defs.lean)

`translateProgram_returns_reduct` identifies finite returns after relabelling
with native returns in the reduct of the target primitive model.
`translateProgram_returns_map` transports the actual Φ observations in both
directions when that reduct equals the original interpreted word model.
`cf_satisfaction_map` uses the same compatibility to compare the translated
Φ and CF sentences. `theta_satisfaction_map` also compares the Φ and numbered
θ sentences along the realization-preserving maps of `CFTheta`, when θ's
extracted primitives agree with the target word model.
[Transport and satisfaction theorems](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Thms.lean)

The shared sentence profile has ordered word captures, one word latch, one
word result, total primitives and one backedge. Each side has independent
finite fuel witnesses. The regression swaps addition and subtraction at width
one, where their interpretations agree on every pair of operands. The map
changes an emitted opcode. The relabelled Φ loop returns zero at block fuel
four after one backedge, and the immediate-exit loop returns zero at fuel three.
An unchanged nonzero latch excludes every finite return.
[Regression](../../../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Regression.lean)

`translateProgram_id` and `translateProgram_comp` identify the emitted graph
and its checked Φ rows after identity and successive typed opcode maps.
`translateProgram_run_comp` gives equality of the actual runner at every input
and block fuel. `translateProgram_returns_comp` identifies its finite returns
with native returns in the successive primitive reducts. The sentence
translation is a comorphism from the existing admitted CF source institution
to the fixed Φ room. Realization-preserving maps commute with the translation
as an equality of explicit Φ sentences.
[Φ coherence](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Thms.lean)

The admissible θ reduct preserves identity and composition on the full runtime
model, including interpretations of stored readback tables.
`theta_satisfaction_comp` compares the twice-reindexed Φ sentence with the
original native sentence in the model extracted from the two actual θ reducts.
The composition regression swaps two pairs of nullary opcodes in three realized
signatures. The forward order takes a backedge and returns zero at fuel four.
Reversing the underlying opcode maps exits at fuel three with one.
[θ reduct](../../../../../Silmaril/SSA/SeaOfNodes/Loop/Theta/Institution/Admissible/Thms.lean) ·
[Composition regression](../../../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Regression.lean)

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Thms +Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Regression'
```

### Varying Φ opcode signatures

`Reindex.Program` stores the emitted preheader bindings and header bindings.
Each incoming Φ column is indexed by the scope at the end of its predecessor.
The header also carries the typed guard and exit operands. `Program.map`
relabels the bindings at their original operand and result widths and retains
those scoped payloads. The artifact can be relabelled using its own syntax.
[Typed programs and translation](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Reindex/Defs.lean)

`Reindex.Realizes` requires the target opcode map to commute with the source
opcode map and the two emissions at each typed profile. Under this law,
`translateProgram_map` equates the two paths on the whole Φ program and
`translate_map` lifts the equality to equations and termination sentences.
`Program.run_map` holds for any typed Φ program at every raw block fuel.
When the target evaluator interprets the emitted primitives as in the matched
CF model, `translateProgram_run_eq` compares with the existing Φ runner at
the same fuel. The return and satisfaction theorems then identify observations
of the independently relabelled program with those of the source in the
primitive reduct along the source opcode map.
[Square and observation theorems](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Reindex/Thms.lean)

The i1 regression moves to a distinct target opcode family and checks that the
actual fourth header binding changes from `addi` to `subi`. It checks both
sentence shapes, exhaustion at fuel three, and a return of zero at fuel four
after a backedge. It also checks the return in the compatible primitive reduct
and reflects failure of universal termination for the unchanged nonzero latch.
[Regression](../../../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Regression.lean)

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Thms +Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Regression'
```

#### Institution and CF comorphism

`Reindex.inst` gives each typed opcode signature a room of Φ equations and
termination sentences and a discrete category of total primitive evaluators.
`Signature.unrestricted` admits every evaluator, and `Signature.Hom.unrestricted`
takes any width-preserving opcode map. The sentence functor applies the
independent `Sentence.map`. The contravariant model functor precomposes the
evaluator with the opcode map. `Sentence.satisfaction` uses `Program.run_map`
at each input and block fuel, so it transports each finite return witness.
[Institution interface](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Reindex/Category/Thms.lean)

`Reindex.comorphism` pulls back the realized CF source institution along
`Emission.sourceFunctor`. An `Emission` pairs a CF realization with its typed
Φ opcode family and emission. Its arrows carry both opcode maps and require
`Realizes` on individual primitives. `Emission.targetFunctor` takes each
pair to the Φ signature whose evaluators satisfy `Interprets`. This condition
fixes evaluation on the emitted primitives and leaves the others free.
`Emission.interprets_reduct` follows from `Realizes` and commutation with CF
realization. The source model map lands in CF's single matched primitive
model. Sentence naturality uses `translate_map`, and comorphism satisfaction
uses the finite-return comparison with that CF model.
[Paired signatures and reduct](../../../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Reindex/Category/Defs.lean)

The public-API regression maps the i1 `addi` binding to tagged `subi` through
the comorphism's signature functor and checks the mapped sentence and its
four-block return. An unrestricted evaluator also gives tagged subtraction a
distinct value at zero operands, making the direction of the reduct observable.
[Regression](../../../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Institution/Regression.lean)

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Category.Thms +Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Regression'
```
