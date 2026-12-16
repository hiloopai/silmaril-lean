# From isolated MLIR to λ_lab, tree SSA and flat SSA

**Neel Krishnaswami** wrote the label calculus, the lexical and ordinary
SSA formalizations, the relational model and the soundness proofs in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`. See
`notes/ssa.md` §§2–4, `lean/SSA/Model/Rel.lean` and the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md). The earlier λSSA
calculus is due to Jad Ghalayini and Neel Krishnaswami,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
The comparisons here are new Silmaril proofs over the unchanged port.

## Two ways to compare compiled programs

The [isolated MLIR compiler](ssa-indexed-mlir-regions.md) implements
each region yield as a function of the region's own parameters. The
following tests answer different questions.

| Question | Theorem |
| --- | --- |
| Do two compiled graphs give the same relation in this model? | `graph_agree` reduces equality in the ordinary SSA evaluator to the source MLIR equation in that model. |
| Are their nested regions provably equal by the inherited λ_lab theory? | `graph_eq_iff` reduces this to literal equality of the two source blocks at the ordered interface. The compilations may use different layouts. |
| Do the labeled relational return and a native λSSA exit agree on an individual packet? | `Form.returns_exits` compares the two compiled codes in their respective native semantics. |
| Can I use an independently supplied graph? | `validate` accepts arbitrary region classes with model-specific denotation certificates. Use `Provable.graph` to obtain the class of a checked graph. |

For example, the Boolean toggle model negates the operand each time
it invokes a body. Two nested calls agree with the identity in that
model. Their graphs have different provable classes.
[Both checks](../../../Silmaril/Calculi/IndexedKrishnaswami/Regions/Relational/Checks.lean)
use the actual compiled flat programs and their dominance derivations.

## Transport an equation

The [public header](../../../Silmaril/Calculi/IndexedKrishnaswami/Regions/Relational/Thms.lean)
exports `SSA.Indexed.MLIR.Regions.Relational`. Choose `Form.label`,
`Form.lexical` or `Form.ordinary` and a spelling profile. The following
example compares mixed flat SSA with the older extrinsic λSSA fragment.

```lean
import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Thms

open CategoryTheory SSA.Indexed.MLIR.Regions

noncomputable example :
    (Relational.Form.ordinary .mixed).institution ≅
      (Presentation.binary .lambdaSSA).institution :=
  Relational.Form.toNative _ _
```

- `Form.institutions` gives an isomorphism in coINS with the existing
  isolated MLIR institution. `Form.compare` changes region syntax.
  `Form.toNative` also accepts intrinsic λ_iter, native LetIter
  and the indexed spellings of λ_iter, LetIter and λSSA. The signature category retains all MLIR profiles.
- `Form.blocks` and `Form.sentences` are bijections with inverses.
  `label_class`, `tree_class` and `graph_class` identify the forward map
  with the native emitters. `Form.Holds` evaluates target classes through
  the [existing provable fragment](../../../Silmaril/SSA/IndexedKrishnaswami/Nesting.lean).
- `Form.observableIso` and `Form.observableNative` carry the extension
  with non-discrete models. `Form.transports_iff` characterizes exactly
  the sortwise functions transporting relational answers.
  `Form.observable_reduct` restricts these functions along the sort map.

## The exact fragment

A judgment remembers both ordered MLIR profiles. Its native SSA context
has one packed input and one exit carrying the result packet. The
singleton exit context in λ_lab denotes a sum with an empty left
summand. `branch_value` and `results_canonical` locate the single
answer on the right. This includes zero inputs and zero yields.

The generated first-order signature has only pure instructions.
`interp` interprets them in Krishnaswami's indexed Elgot Freyd model
of types and relations. `step_eq` proves equality with the existing
MLIR instruction relation on all runtime values. `block_value` and
`branch_agree` use native evaluation adequacy. Since arbitrary total
first-order models separate distinct blocks, `branch_eqv` proves that
even provable equality cannot collapse two different compiled blocks.

`Form.Normal` admits exactly the classes provably equal to such
branches on data interfaces. All representatives of these classes are
allowed. λ_lab uses `LEqv` after expansion. Lexical SSA uses
`Rgn.Eqv`, and flat SSA uses this equality after nesting with its own
dominance derivation. This quotient can identify different binary
expansions. The inverse on classes and the strictification that chooses
a dominance derivation are noncomputable.

Independently of MLIR, `labelTreeIso` compares λ_lab computation
regions at list exits with lexical trees, for any family of Freyd
backgrounds. It uses the [existing label readback](../../../Silmaril/SSA/LexEquations/Reflection/Thms.lean)
and composes with `SSA.Indexed.Provable.nestingIso` for flat programs.
It concerns computation regions at list exits. It does not cover
arbitrary stoup judgments.

## Larger signatures and linked equations

`nativeSignatures` composes the generated first-order vocabulary with
the typed SSA packet signature. `native_reduct` proves that interpreting
a source reduct gives exactly the native Freyd reduct.
For an import `f : S ⟶ T`, `Linked.satisfaction` tests a local equation
compiled in `S` and imported into `T`. It is equivalent to MLIR
satisfaction after renaming by `f`.

`Linked.inclusion` translates linked MLIR equations into the wider
language of linked native judgments with standard models.
`Linked.morphism` expands those models and imports sentences from the
[relational Freyd institution](../../../Silmaril/SSA/CalculusInstitution/Freyd.lean)
over arbitrary SSA signatures. These directions matter. Arbitrary
interpretations of the generated function primitives need not admit a
source reduct, as `Boundary.no_reduct` proves.

The isomorphism concerns pure total MLIR with isolated single-block
bodies. It gives no inverse for all CFGs, arbitrary dialects, effects
or capturing bodies. It makes no assertion about literal graph equality,
execution cost or preserving sharing.

## Check

```sh
lake build --wfail +Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Checks
lake env leanchecker --fresh Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Checks
make check CHECK_TARGETS=+Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Checks
```
