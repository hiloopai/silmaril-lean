# Indexed control and separation judgments in Neel Krishnaswami’s calculi

**Neel Krishnaswami** wrote the binary calculi, models, rules and soundness
proofs in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and the [source guide](ssa-krishnaswami.md) for provenance and third-party
references. The ordinary constructors, judgments and binder conventions
here are adapted from his work. The indexed syntax, comparison maps and
proofs below are Silmaril extensions. They make no corrections to the source.

Import [Silmaril.SSA.IndexedConcurrent.Thms](../../../Silmaril/SSA/IndexedConcurrent/Thms.lean).
Names below are in `SSA.Indexed`. The foundations are the
[ordered presentations of λ_lab and λ_iter](ssa-indexed-krishnaswami.md)
and the [linked separation institution](ssa-separation-institution.md).

## Source correspondence

| Source in *ssa-v2* | Indexed API | What it preserves |
| --- | --- | --- |
| `lean/SSA/{Ref,Conc}/Term.lean` | [RControl, CControl](../../../Silmaril/SSA/IndexedConcurrent/Defs.lean) | Model, context, stoup, result sort, operations and annotations |
| `lean/SSA/{Ref,Conc}/{Ren,Subst}.lean`, `Conc/MetaTerm.lean` | [Binding](../../../Silmaril/SSA/IndexedConcurrent/Binding.lean), [Substitution](../../../Silmaril/SSA/IndexedConcurrent/Substitution.lean) | Value and stoup substitution through the raw grammar |
| `lean/SSA/Ref/{Assn,Judge}.lean`, `Conc/Judg.lean` | [RJudgment, CJudgment](../../../Silmaril/SSA/IndexedConcurrent/Judgments.lean) | Both typing modes, region and label typings, region and label equations |
| `lean/SSA/Ref/{Valid,Equal,Beta,Sound}.lean`, `Conc/{Valid,ValidTot,EffValid,EqSem,Sound}.lean` | [Institution](../../../Silmaril/SSA/IndexedConcurrent/Institution.lean), [Equations](../../../Silmaril/SSA/IndexedConcurrent/Equations.lean), [Rules](../../../Silmaril/SSA/IndexedConcurrent/Rules.lean) | Meaning and soundness at the original refinements and effects |

The corresponding notes are `notes/lab-assertions.md` §§1.2, 4, 5.5–5.6,
`notes/lab-assertions-par.md` §§1.1, 10.2, and `notes/concurrent/`
(`syntax.md` §§1.2, 2, `model.md` §5.11, `equations.md` §§4.1, 4.5, 4.12).

## Syntax and binding

`RControl d I Γ l p` expands to `SSA.Ref.RTm I Γ l p`.
`CControl d T Γ l p` expands to `SSA.Ref.CTm T Γ l p`.
The distinguished exit label of type `l` is the *stoup*. The result
`p` distinguishes a region from a label accepting an argument.
The existing `Dialect` admits binary, unary/binary, indexed and mixed
spellings. `Form d n` records the spelling at an ordered family of
`n` slots. Pure operands use `Expr`. Label tuples, projections and
region switches use `tuple`, `get` and `cases` recursively, including
under all ghost, parallel, thread and lock constructors.

- At arity zero a label tuple expands to `top` and a switch to `abort`.
  At arity one the label operations are identities and the switch binds
  its scrutinee with `let_`. Larger folds associate to the right with
  no trailing unit. Repeated types retain distinct positions.
- `expand_quote` gives literal recovery of every native term and full
  judgment in each dialect. The four `split` definitions supply
  `Split.equiv` on classes modulo identical expansion. A raw singleton
  tuple and its child can be distinct. No semantic equations are needed
  to identify their classes.
- `expand_subst`, `expand_ren`, `expand_wk` and `expand_ssubst` give
  literal commutation. `subst_comp` and `ssubst_subst` state the two
  composition laws after expansion. Value substitutions take native
  pure operands. An indexed family can supply these by expansion.
- A residual switch arm inserts the intermediate sum *below* the
  payload. Ghost assertions move along the lifted substitution.
  The `fork` formulas and child see the original environment. Only
  the parent continuation binds the thread ID. The child has its own
  stoup, as do both branches of `par`. The parallel continuation binds
  both results. A new stoup also shadows the old one in `fix` and `slet`.
- [Unpack](../../../Silmaril/SSA/IndexedConcurrent/Unpack.lean) uses the
  shared SSA `bindings` telescope and `field` addresses. `den_unpack`
  evaluates the body in `patternEnv`. `pattern_outer` preserves old
  variables and `pattern_field` identifies each field with its ordered
  component. The telescope includes intermediate products and consumes
  the unit at arity zero.

## Trees, typing and equations

Both `den` functions use the native trees of expanded code. `den_quote`,
`den_smul`, `den_subst`, `den_ren` and `den_ssubst` give exact recovery,
equivariance, reindexing of environments and composition at the stoup.

- [Labels](../../../Silmaril/SSA/IndexedConcurrent/Labels.lean) proves
  `den_tuple` and `den_get` at the tagged input `labelAt`. Every input
  is covered. `refinements_at` and `refinements_fx` recover the assertion
  and effect of the selected label, also over `T.parts`.
- [Cases](../../../Silmaril/SSA/IndexedConcurrent/Cases.lean) proves
  `den_cases` for any scrutinee whose value at the given environment is
  `dataAt I A i z`. The result is the tree of arm `i` in the original
  environment extended by `z`. `get_tuple`, `tuple_get`, `cases_tag`
  and `cases_eta` are β and η equalities of entire denotations.
- `RJudgment.holds_iff` identifies the indexed contract reading with
  `Judg.Valid`. A refined equation checks both partial typings with entry
  effects removed and agreement of outcomes on compatible whole states.
  `CJudgment.valid_iff` covers safety and effects. For equations this
  checks partial safety of both sides. `CJudgment.sem_iff` additionally
  uses the source equality `eqs b` selected by the equation flag.
- For identical denotations, `eqReg_iff_of_den` and `eqLab_iff_of_den`
  characterize the full equation by partial validity of one operand.
  The concurrent proof needs machine equivariance and `NomSepAlg.W1`.
  The refined proof uses the effect with no predicate. This lets the
  tree laws above discharge the equality part without discarding safety.
- `der_tuple` and `der_get` construct native derivations. For concurrent
  typing they use only the enabled introduction or projection rules.
  `der_quote` preserves and reflects native derivability.

Terms and judgments use the native nominal and separation structures,
a signature, and a model over an infinite type of decidable names.
`RJudgment.sound` needs machine equivariance, no invention of names,
W1, W2, valid action specifications and valid supplied region axioms.
`CJudgment.soundOn` uses the source's equivariance, no invention, W1,
W2, locality, valid action specifications and effect generators. It
requires satisfaction of the supplied laws if the law rule is enabled,
and preservation of effects at flag `false` if either effect-transfer
rule is enabled. The presentation equivalences do not need these
soundness hypotheses.

## Which institutions are equivalent?

Fix the native model, context, input and exit sorts, resources and
judgment interpretation. A linked signature supplies an interpretation
of assertion and code names. Morphisms are commuting triangles.
The model category at each link is the discrete category of inputs.
[Contracts](../../../Silmaril/SSA/IndexedConcurrent/Links.lean) provides the following comparisons.

1. `pullIso` compares interpreting raw code by a function with
   postcomposing links by its signature map. `entails_pull` transports
   and reflects arbitrary premises and conclusions.
2. `links` gives an equivalence of slice categories for a code bijection.
   `expansionIso`, `quotationIso` and `changeDialect` give natural
   isomorphisms of the room functors over those equivalences.
   `entails_classes` connects raw consequence to class consequence.
3. `RControl.institutionIso` and `CControl.institutionIso` instantiate
   this comparison at each local judgment. The comparison retains
   assertion entailments, triple sentences at the source of a link,
   all input models and their morphisms. `CControl.equationIso` uses
   pairs of independently normalized operands and the source support
   bound. Refined agreement remains an assertion entailment.

The input is an environment for a region and also includes an argument
for a label. The effect interpretation, equality semantics and obligation
tokens do not change. There is no equivalence asserted between the
refined and concurrent models, nor any transport of model-dependent
assertions across changes of the underlying machine.

## Limits and checks

Derivability is evaluated in the source calculus on expanded judgments.
There is no independent indexed proof calculus or completeness claim.
The ordered extensions affect data, cases and label products. The
source's binary `par` and single-child `fork` retain their scheduling
semantics. No associativity of scheduling, race freedom or liveness
follows from the presentation alone.

[Checks](../../../Silmaril/SSA/IndexedConcurrent/Checks.lean) exercises
three repeated unit alternatives, a fork/join branch, stoup shadowing
in both calculi, a restricted concurrent derivation, two full projection
equations and distinct raw terms with the same expansion.

```sh
lake build --wfail +Silmaril.SSA.IndexedConcurrent.Checks
make check CHECK_TARGETS=+Silmaril.SSA.IndexedConcurrent.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedConcurrent.Checks
```
