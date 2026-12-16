# Sequential calculi and SSA

For later proofs and changes to the open items below, see
[**current coverage**](current.md).

Neel Krishnaswami's λ_iter, EEC† and λ_lab (`lambda-iter-and-eec.md`), proofs (`proofs.md`)
and SSA (`ssa.md`) are the sources. Numbers in the first five sections refer
to *proofs* unless marked otherwise. The last two sections use *ssa*.
See the [checked target headers](checks.md#silmaril-results),
[status key](README.md#reading-the-checklists) and the
[existing let-family APIs](integration.md#let-family). Names here refer to
the source, including its own corrections. The relevant source crosswalks
are *proofs* §§10–11 and *ssa* §5.

The target already exports the sequential names indexed in
[declarations.tsv](declarations.tsv) at the audited revision. An
unchecked item below can ask for more than the corresponding Lean
statement, for example agreement with a rule in the paper or removal
of a hypothesis. Checked items refer to the stated scope only.

## Categories

- [x] §§1.1–1.2. [Categories](comparisons/foundations.md#categories)
  match (F1–F6) to `IndexedFreyd`. Over a cartesian distributive
  base the fibre has composition by parameterized bind. Reindexing
  is functorial. `sumColimit` and `zeroInitial` use pure injections.
- [x] §§1.3–1.6. Centrality concerns the pure maps. The native
  Freyd action recovers sequencing and strength. `nativeStrong`
  transports the iterator to the chosen sums. `hat` keeps the
  parameter on feedback, `dagger_tilde` also at the exit.
- [x] §1.7. Krishnaswami’s [inverse constructions](../../../Silmaril/SSA/Krishnaswami/Cat/FreydEquiv/Thms.lean)
  `freydEquivIndexed` and `elgotFreydEquivIndexed` recover
  both structures over a **fixed** cartesian distributive base.
  The second includes iteration.
- [x] §§1.8–1.9. `StrongElgotMonad.toIndexedElgotFreyd_eq`
  identifies direct and transported structures.
  `StrongElgotMonad.hat_eq` and `ElgotFreyd.hat_eq` identify
  the parameterized operations. Strength is explicit.
  No commutativity premise is needed.

- [x] **Image** [Reconstructing categorical models](../guides/ssa-kleisli-image.md).
  At fixed value category the monad inclusion is fully faithful.
  Membership up to isomorphism requires a generic computation
  at **every** result object, natural in the context. Essential
  surjectivity holds exactly when every admitted background
  has at most one computation at each profile.
  **Negative** Over Set, in any inhabited component,
  `set_not_axiomatizable` excludes every theory of linked
  equations defining the image. A constant lift preserves
  the theory while losing representability.
- [x] **Later negative result** [Consequence over Set](README.md#results-published-after-the-replay).
  Even at a finite signature, every strong Elgot monad
  can satisfy an implication between closed equations
  that fails in an indexed Elgot Freyd model on the
  same base. The separating implication needs every
  one of its countably infinite premises. Pure value
  consequence agrees on every base. On Set the same
  holds for computation equality at pure grade.
- [x] **Negative** [One open premise suffices](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/docs/projects/compilers/ssa-finite-consequence.md).
  `Freeze.separation` uses `step(next(x)) = step(x)` on
  the same finite signature. Freezing the argument of every
  call in the loop preserves the computation in all strong
  Elgot monads on Set satisfying this premise. A categorical
  model on Set satisfies it and distinguishes the loops.
  `monadic_satisfiable` supplies a model of the premise.
  `monadic_not_valid` excludes this rewrite without it.
- **Later** [Ideal countermodels](https://github.com/hiloopai/silmaril-lean/blob/bbdef39fc44c01ff3ce37a1877a9b2e366cf9258/docs/projects/compilers/ssa-principal-consequence.md).
  Every equation refuted on the categorical background of the
  one-premise example admits a monadic countermodel on Set.
  An unconditional separation would need another background.
- [ ] **Research** Compare premise-free validity of arbitrary
  effectful equations in the two model classes over Set.

## Calculi

The [rule comparison](comparisons/translations.md#calculi) distinguishes
the effect on a term from the effect at which an equation is derived.

- [x] λ_iter §1, proofs §§0.1–0.3, 2.1. Equations at the impure
  effect include sequencing, pure subsumption, binding of pure
  instructions and Krishnaswami’s added pair-let associativity.
  `effectFree_iff` characterizes literal retyping by subsumption.
- [x] λ_iter §§2–3.1. EEC† computations have at most one stoup.
  Thunk takes the empty stoup. Linear application can be impure.
  `isData_iff` characterizes the first-order grammar. Instructions
  have separate direct and label interpretations.
- [x] λ_iter §§3.2, 6, proofs §2.2. λ_lab uses first-order pure
  values, a label stoup, products and arrows. Labels cannot
  escape as data. `decode_loop` and `label_loop` compare
  tagged feedback without assuming termination.
- [x] §§0.4, 2.1–2.2, 3.1–3.4. Renaming, pure and stoup
  substitution, record dispatch and η agree with the indexed
  interpretation at the indicated judgments. **Negative**
  `substitution_breaks_purity` excludes literal preservation
  of the EEC† purity test under arbitrary value substitution.

## Translations

- [x] §§4.1–4.3. [Translations](comparisons/translations.md#translations)
  track the indices in `Tm.E`, `Tm.C` and `LTm.D`.
  `embedding_purity` reflects the purity test.
  `Cren_affine` and `Cren_size` bound syntactic duplication
  of the continuation. Abort can omit it.
- [x] §§5.1–5.4. Krishnaswami proves both
  [semantic round trips](../../../Silmaril/SSA/Krishnaswami/Trans/Denot/Thms.lean)
  (`Interp.interp_D_C`, `Interp.interpL_C_D`).
  The [institution comparison](../guides/ssa-freyd-institution.md)
  retains the judgment index and dispatch for general exits.
- [x] §§6.1–6.4. Stoup substitution in `Cren` is literal
  with weakening. `Tm.C_pure` and `Tm.C_subst` use label
  equations. Decoding a stoup substitution sequences the body
  before the replacement label.
- [x] §§6.5–6.9. [Equation equivalences](#completeness) for
  impure terms, regions and labels use `Eqv.D_C` and
  `RoundTrip.C_D`. The former decodes CPS with an
  arbitrary continuation to a let. The latter substitutes a
  tabulated continuation for the stoup. `Interp.sound_lab` gives direct label soundness.
  Retain the continuations and exit shape in the inverse.
- [x] §§7.1–7.5. EEC† duality exchanges stoup and result.
  Substitution of equals uses stability of the side condition
  under renaming. Duality requires transport of admissible maps
  in both directions. Syntactic purity meets both requirements.
  **Negative** `double_dual_not_literal` rules out syntactic
  identity even with a stoup. The involution is equational.
- [x] §§7.6–7.7. `dc_dc_stoup`, `dc_dc_empty`, `dc_iff_pure`,
  `Tm.C_eq_E_dc` and `LEqv.toCEq_pure`. Retain transports along type
  equalities and the extra unit elimination in the empty-stoup case.

## Models

- [x] §§8.1–8.3. [Enrichment and models](comparisons/foundations.md#models).
  `homComp_unique` characterizes enriched composition.
  `realizeFullyFaithful` and `realize_pull` identify fibre arrows
  with contextual arrows on copowers of the direct unit and,
  dually, powers of the answer object.
- [x] §8.2, §10(2). [Strong indexed monads](../../../Silmaril/SSA/StrongIndexed/README.md).
  The adjunction uses copowers of the unit and hom from the unit.
  `directElgot_eq` and `labelElgot_eq` recover the entire
  indexed structures, each from its own monad with iteration.
  `monadIso_strength` and `monadIso_dagger` give the
  compatibility of the induced isomorphism, the latter assuming
  preservation of the indexed iterators.
- [x] §§8.4–8.9. The [interpretation comparison](comparisons/foundations.md#models)
  treats both substitutions, the two Kleisli forms, duality and
  fragment agreement including type transports. EEC† soundness
  requires validation of both uniformity rules.
- [x] §§8.10, 11.3. In types, quotient presentations give
  algebras and pairing with the dual gives both Kleisli
  comparisons preserving iteration. Powers and copowers
  agree up to isomorphism. Strength on Set is unique.
- [x] §10(1, 3). `StrongIndexed.Closed.exists_elgotModel`
  supplies a model for a strong Elgot monad over a cartesian
  distributive closed base with equalizers and algebra coequalizers.
  On more general bases `exists_elgotModel_iff` characterizes
  realization in terms of one-sided model data with linear
  evaluation, fullness and free algebras. Distributivity alone
  does not supply these data in this theorem. `SetAlgebras.em_cocomplete`
  gives all small colimits for Set monads without a rank hypothesis.
- [x] §§0.4, 10(3). For [Moggi’s first-order do-notation with sums](../../../Silmaril/SSA/ModelPurity/Metalanguage/README.md),
  `Interp.sound_of_validates` covers any derivation over a strong
  monad on a cartesian distributive base, given validity of the
  extra primitive equations. Higher-order extensions are separate.
- [x] §8.11. The [answer-object theorem](../../../Silmaril/SSA/Krishnaswami/Model/AnswerObject/Thms.lean) preserves the noncommutative counterexample
  `evalBoth_not_mul_list` to using arbitrary answers.
- [x] §8.12. The pinned `EEC.Interp.validates_pure` uses the full
  interpreter. [Silmaril’s pure interpreter](../../../Silmaril/SSA/ModelPurity/README.md)
  uses neither iteration operator. `PureInterp.fundamental`,
  `good_ret` and `good_lab` recover the two purity conclusions
  for the model of §8.1. `val_agrees` and `cmp_agrees` compare
  the interpretations in an Elgot model.
- [x] §8.7, §8.12. `pres_iff_pure` characterizes semantic purity
  on good copowers. `ceq_closure` and `veq_closure` prove
  conservativity of closing a uniformity side condition under
  derivable equality. This leaves open whether all semantically
  pure terms are provably equal to syntactically pure terms.
- [x] λ_iter §7(5), proofs §§8.1, 8.12.
  [Stored procedures](../guides/ssa-higher-eec.md) take a parameter
  and the caller’s stoup. `Native.call_close` and `close_call`
  give β and η. `homPower` and `storedEquiv` recode both
  instruction interpretations without assuming a closed base.
  **Negative** `resume_no_pure_equivalent` forces a stored
  thunk in the relational model. In a signature with no pure
  instructions this term, which uses no primitive or loop,
  has no provably equal syntactically pure representative.
- [x] §11.1. `TypeModel.relEquiv_iter` identifies relational
  and powerset **finite** reachability. The [separation proof](comparisons/foundations.md#models)
  extends the pinned EEC† result from `Side.none` to pure
  uniformity given a relational interpretation. **Negative**
  `inconsistent_injections` uses a pure unit-to-zero
  instruction. Separation requires a restriction on the signature.

## Completeness

- [x] §§9.1–9.2. `Eqv.iff_C`, `LEqv.iff_D_reg`, `LEqv.iff_D_lbl` and
  `complete_iff`. The [equivalences](../../../Silmaril/SSA/Krishnaswami/Trans/Equivalence/Thms.lean) give both directions.
- [x] §§9.3–9.4. [Syntax quotient](comparisons/foundations.md#completeness).
  `interpP_iff` reflects pure equations. `typeIso_eq`
  identifies the object maps with equality transport.
  `interp_packed` recovers the packed term. The loop case
  uses uniformity for the pure state encoder.
- [x] §9.5. `Eqv.iff_interp`, `LEqv.iff_interp` and the ordinary Freyd
  variants (`Eqv.iff_interp_elgotFreyd` and `LEqv.iff_interp_elgotFreyd`). The [indexed](../../../Silmaril/SSA/Krishnaswami/Complete/Complete/Thms.lean)
  and [ordinary](../../../Silmaril/SSA/Krishnaswami/Complete/Freyd/Thms.lean)
  versions quantify over models in universe zero. The result concerns the
  two fragments with their indicated equations.
- [x] λ_iter §7. [Graded effects](../guides/ssa-graded-iteration.md).
  `directAt_iff_models`, `regionAt_iff_models` and
  `labelAt_iff_models` characterize admissible bounds modulo
  the indicated equations in filtered universe-zero models
  respecting primitive costs. `controlAt_iff_D` and
  `directAt_iff_C` compare bounds under decoding and CPS.
  This classification gives no algorithm to minimize effects.
- [x] λ_iter §7. [Function values](../guides/ssa-higher-eec.md).
  Over a closed base, `value_valid_iff` and `compute_valid_iff`
  preserve and reflect validity after expanding primitive
  instructions into closed values. The two interpretations of
  an effectful symbol remain separate. **Negative**
  `model_without_closure` gives an EEC† base lacking the
  required exponential. `no_data_encoding` excludes encoding
  all functions on ℕ by first-order data in Set with base ℕ.
- [ ] **Research** Compare the uniformity condition with the
  paper calculus and extend to linear data. Semantic preservation
  of expanded terms leaves translation of derivations and full
  EEC† completeness separate from the two fragment theorems.

## Lexical

- [x] §§1–2.1. [Paper fragment](comparisons/lexical.md#scope-and-translation).
  Identify nonbottom effects, take variable slots at bottom
  and fix instruction endpoints. `paper_iff_no_iter`
  characterizes the restriction on expressions.
- [x] §§2.2–2.4. (Rec), (E1), (W1–W3), (E2a–c) and inherited
  congruence use pure value substitution, lifted records and
  contravariant restriction of exits. **Negative**
  `Examples.projection_not_pure` refutes unconditional purity.
  The record operations preserve purity of their inputs.
- [x] §2.4. **Negative** `Examples.twoLabels_depths` gives two
  loop occurrences from one group in literal decoding.
  [Shared lowering](comparisons/lexical.md#one-loop-per-where)
  preserves equality on the port grammar. `lower_depths`
  preserves the list of syntactic depths on paper inputs.
- [x] §§2.5–2.6. [Fix and where laws](comparisons/lexical.md#fix-and-where-laws)
  cover Dead, Bekić, Dinat, U, NR, Pres, Dist, Perm, BW and
  BW-rec. Pres requires a pure state map. For DW, Fuse and DC1,
  `targets_iff` checks every jump including unused blocks.
  Rebracket label lists under nested groups.
- [x] [Additional lexical derivations](../guides/ssa-reorder.md).
  `Rgn.tr_lren_of_lsubst` specializes (E2b) to (E2c).
  `Rgn.wh_fuse_b'` proves (Fuse b′) with the inner group outside
  the distinguished parameter’s scope. `Rgn.wh_dc1_of_dead` proves
  (DC1) by splitting a joint fix and removing dead blocks.
- [x] §2.7. [Forward E3](comparisons/lexical.md#forward-rules-and-the-converse).
  `LexEquations.ExprEq.sound` maps expression rules to λ_iter.
  `RegionEq.sound` maps region rules to inherited equality.
  Paper codiagonal is singleton, port codiagonal group-sized.
  Uniformity needs a pure map and an equation in the same theory.
- [x] §5.3. **Reduction** At fixed signature and context
  [`unary_reflection_iff`](../guides/ssa-lexical-reflection.md)
  reduces the converse to one exit and one label per recursive
  group. Packing has a left inverse in the paper rules.
- [x] §5.3. **Region converse proved.**
  [`SSA.LexicalReflection.region_iff_inherited`](../../../Silmaril/SSA/LexicalReflection/Thms.lean)
  identifies `RegionEq` with inherited equality when both
  endpoints satisfy `IsPaper`. Only iteration *in expressions*
  is excluded. Blocks can be mutually recursive, at any depth,
  with zero or more exits and arbitrary instructions.
  `quote_eqv` translates λ_iter proofs, including uniformity,
  into region proofs. `readback_iff_lab` and `readback_tr`
  discharge both readback obligations. `group_codiag` derives
  the group rule from the singleton presentation.
- [x] [Standalone expression tests](../guides/ssa-expression-reflection.md).
  `possible_iff_separate` distinguishes the two injections
  of unit exactly when the input admits no pure term of
  empty type. `realize` extends consistent pure calls to
  a total interpretation. `focus` puts a loop-free term
  in evaluation order at the original bound.
- [x] §5.3. [Standalone expression reflection](../guides/ssa-expression-reflection.md).
  `SSA.ExpressionReflection.paper_iff` characterizes equality
  at the loop-free expression bound by λ_iter equality.
  `value_iff` recovers the pure value rules, `lab_iff` uses a
  single return arrow and `models_iff` uses all the separating
  action-tree interpretations. Intermediate equations may
  use iteration. No restriction on primitive symbols or
  inhabitedness of the context is needed.
- [x] §5.3. `reflection_iff` reduces **region** reflection to two
  properties of readback in the paper theory. `finite_value_iff`
  and `PureTree.inherited_iff` prove reflection on pure terms
  and regions with no pure instruction symbols and inputs built
  from zero, one, products and sums. Exits need no such restriction.
  For an effectful fragment allowing a cyclic tail, see
  [words and marked decision trees](integration.md#let-family).
- [x] §2.8. [Shared back-translation](../guides/ssa-sharing.md).
  `SSA.Sharing.tr_back` uses the flattened exit environment.
  `tab_back` and `tr_enter` recover the record and each projected
  leaf. Bind case continuations and recursive entries once.
  `back_size` gives the bound `24 * labSize u + 6 * interfaceSize L`
  at constant cost per reference. `strict_link_eqv` allows the
  caller to have its own recursive blocks.

## Ordinary

- [x] §§3.1–3.5 (D1–2). [Blocks and scope](comparisons/ordinary.md#blocks-scope-and-trees).
  `exact_jump` identifies occurrences. Unused permissions
  can create extra paths. `checkDominance_iff` and
  `findIdom_iff` decide the reachable criterion. All-path
  dominance at a dead block is vacuous.
- [x] §3.6 (P, N-dom, N1–4, N2′, H1). The [nesting
  proofs](../guides/ssa-nesting.md) establish Krishnaswami’s hand
  argument with consistency, reachability and local freshness.
  **Negative** `freshness_needed`, `unreachable_fork` and
  `invalid_intermediate` show why the hypotheses and jump
  visibility matter.
- [x] §§4.1–4.2 (R1–2, R4–5). [The printed algorithms](comparisons/ordinary.md#conversion-and-equality)
  agree with the port up to inherited equality. `Collect.basic`
  uses a normal body and basic accumulator. `case_overlap`
  exhibits different equal-meaning outputs, `needs_anf`
  refutes sufficiency of atomicity alone. Erasure on the
  retained tree recovers the region literally. Rebuilding
  on reachable dominators can drop dead labels.
- [x] §4.3 (S1–3, H2–3, R3). Sink and hoist preserve meaning
  with the jump visibility test. On a finite reachable graph
  the dominator tree bounds the added ancestor pairs.
  `reg_eqv_general` prunes first. The alternative single-loop
  argument is outside the comparison.
- [x] [Constructing the witness](../guides/ssa-reorder.md).
  `SRgn.sameBlocks_iff_reorder` tests agreement of the unshrunk
  blocks after matching labels and binding types.
  `SRgn.reorderOfSameBlocks` constructs the reordering even
  across different nestings. `changed_eqv` and
  `changed_no_reorder` show that inherited equality alone
  does not give a reordering.
- [x] §4.4 (DC2–3). Restrict to a parent-preserving subtree
  with a derivation. `Der.thin_below` constructs a consistent
  global thinning if the remaining instructions and strict
  descendants need none of the removed definitions. Keep
  effectful operations.
- [x] §§5.7–8 [Parameters and infeasible edges](../guides/ssa-parameters.md).
  `drop_iff` detects syntactic weakening. `eliminate_eqv` proves
  equality for the whole recursive group. `prune_sound` allows
  arbitrary bodies at removed labels when the syntactic cut
  succeeds. `specialize_of_simplify` uses a checked specialization.
- [x] §3.6 [Leißa–Griebler comparison](../guides/ssa-parameters-lg.md).
  `nesting_dominance` uses **literal** function references.
  `no_static_edge` and `no_direct_layout` distinguish invoking
  an escaped closure from a jump to its code. `Table.pass_pack`
  validates finite tagged closures with first-order environments
  and targets visible at the receiver.
- [x] §§3.6, 4, 5 item 8. [Typed closure conversion](../guides/ssa-closure.md)
  starts from typed continuation-passing programs with
  a finite code table and recursive environments.
  `Scope.layout_iff_dominates` tests availability at **creation**
  on a fully reachable parameter graph. With first-class
  continuations, a caller can lie outside the subtree.
  `Program.exact_jumps` and `derives_dominators` justify
  the ordinary target. `ordinary_results` preserves and
  reflects finite relational returns. `infinite_iff` compares
  infinite calls at dispatcher boundaries. The signature has
  two additional pure operations, for saving and requesting
  a closure. These results leave observations inside an
  individual primitive outside the comparison. Parsing
  and elaborating a general source language are separate.
- [x] [Infinite typed CPS calls on the emitted graph](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-closure-paths.md).
  `ordinary_infinite_iff` and `ordinary_history_iff` compare
  infinite paths on the ordinary register machine with the source
  calls and their ordered primitive replies, even on silent tails.
  Each activation takes a bounded positive number of effects and
  jumps. Administrative jumps alone cannot sustain divergence.
  The register machine uses global names without a dominance tree.
- [x] [§5 item 6](comparisons/ordinary.md#scope-of-the-comparison).
  Ordinary blocks allow nested values, bind payloads and end
  at abort. Exact labels and minimal scopes eliminate unused
  permissions. Reorderings fix main, which has neither a
  parameter nor a target label.
