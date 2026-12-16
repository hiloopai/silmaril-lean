# Sequential calculi and SSA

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

- [ ] §§1.1–1.2. Distributive base, indexed composition, coproducts, reindexing,
  case extension and pure projections. Match (F1)–(F6) against
  `Cat.Distributive` and `Cat.IndexedFreyd`.
- [ ] §§1.3–1.6. Freyd composition and action, central pure maps, parameter
  retention (`dagger_tilde`) and transport of iteration to the indexed
  structure. Check strength and the chosen coproducts.
- [ ] §1.7. Recover ordinary composition and action from indexed bind, prove
  the iteration comparison, then both inverse equalities of structures.
  `freydEquivIndexed` and `elgotFreydEquivIndexed` use a fixed base.
- [ ] §§1.8–1.9. Explicit strength, strong Elgot laws, Kleisli construction
  and direct versus transported operations (`toIndexedElgotFreyd_eq`,
  `hat_eq`). Do not impose commutativity.

## Calculi

- [ ] λ_iter §1, proofs §§0.1–0.3, 2.1. Two effects, typed variables,
  instructions, products, sums, initial type, let and feedback. Compare
  `Iter.Syntax`, `Iter.Eqv` and `Iter.Derived` rule by rule. Equations are
  at the impure effect, with subsumption for pure terms. Include the added
  `let-pair-assoc` conversion and binding of pure instructions.
- [ ] λ_iter §§2–3.1. EEC† value/computation types, optional stoup, explicit
  thunk/force, linear application, tensors, sums, iter and fix. Separate data
  from types involving `U`. Check the two interpretations of each effectful
  instruction and the purity test excluding linear application.
- [ ] λ_iter §§3.2, 6, proofs §2.2. `Lab.Syntax`, `Lab.Eqv` and
  `Lab.Derived`. Label products, abstraction, application, stoup binding,
  regions, fix and pure uniformity. Preserve the restriction against
  storing a label as data or capturing the stoup in a thunk.
- [ ] §§0.4, 2.1–2.2, 3.1–3.4. Renaming, simultaneous pure substitution,
  stoup substitution, congruence, strong η, dispatch/tabulation and
  pack/unpack. Compare `Interp.interpP`, `interp`, `interpL`, pure
  interpretation, substitution and `Interp.sound` in indexed models.

## Translations

- [ ] §§4.1–4.3. Intrinsic typing of the embedding `Tm.E`, continuation
  translation `Tm.C` via `Cren`, and decoding `LTm.D` including purity.
- [ ] §§5.1–5.4. Dispatch lemma E, decoding theorem A, continuation theorem B,
  and both semantic round trips (`Interp.interp_D_C`, `Interp.interpL_C_D`).
- [ ] §§6.1–6.4. Continuation congruence and substitution, translation of
  pure terms, and decoding of a stoup substitution as a let.
- [ ] §§6.5–6.9. Equation preservation both ways, syntactic round trips
  `Eqv.D_C` and `RoundTrip.C_D`, and direct label soundness
  `Interp.sound_lab`. Track dispatch and both label and region cases.
- [ ] §§7.1–7.5. EEC† duality on types, contexts and terms, substitution and
  equation preservation. Record stability under renaming of the uniformity
  side condition and the relation between the two side conditions.
- [ ] §§7.6–7.7. `dc_dc_stoup`, `dc_dc_empty`, `dc_iff_pure`,
  `Tm.C_eq_E_dc` and `LEqv.toCEq_pure`. Retain transports along type
  equalities and the extra unit elimination in the empty-stoup case.

## Models

- [ ] §§8.1–8.3. Enriched hom in context, powers, copowers, products,
  coproducts, two indexed calculi `Model.Kd` and `Model.Kl`, Elgot structure
  and its dual. Compare the chosen tensors and indexing functors
  with the corresponding [native presentations](integration.md#let-family).
- [x] §8.2, §10(2). [Strong indexed monads](../../../../Silmaril/SSA/StrongIndexed/README.md).
  The adjunction uses copowers of the unit and hom from the unit.
  `directElgot_eq` and `labelElgot_eq` recover the entire
  indexed structures, each from its own monad with iteration.
  `monadIso_strength` and `monadIso_dagger` give the
  compatibility of the induced isomorphism, the latter assuming
  preservation of the indexed iterators.
- [ ] §§8.4–8.9. Typed interpretation, both substitutions, Kleisli forms,
  soundness (`EEC.Interp.sound_val`, `EEC.Interp.sound_cmp`) with the
  uniformity hypothesis, dual interpretation and agreement of
  the direct and label fragments. Check heterogeneous equalities.
- [ ] §§8.10, 11.3. `Model.Alg`, `Model.KleisliModel`,
  `Model.KleisliFragments`. `KleisliModel.exists_elgotModel` supplies two
  Kleisli equivalences preserving iteration. Check quotients of free
  algebras, product with the dual, strength uniqueness and fragment
  interpretation (`KleisliModel.interp_direct`, `KleisliModel.interp_label_reg`,
  `KleisliModel.interp_label_lbl`). The identifications of powers and copowers are
  isomorphisms.
- [x] §10(1, 3). `StrongIndexed.Closed.exists_elgotModel`
  supplies a model for a strong Elgot monad over a cartesian
  distributive closed base with equalizers and algebra coequalizers.
  On more general bases `exists_elgotModel_iff` characterizes
  realization in terms of one-sided model data with linear
  evaluation, fullness and free algebras. Distributivity alone
  does not supply these data in this theorem. `SetAlgebras.em_cocomplete`
  gives all small colimits for Set monads without a rank hypothesis.
- [x] §§0.4, 10(3). For [Moggi’s first-order do-notation with sums](../../../../Silmaril/SSA/ModelPurity/Metalanguage/README.md),
  `Interp.sound_of_validates` covers any derivation over a strong
  monad on a cartesian distributive base, given validity of the
  extra primitive equations. Higher-order extensions are separate.
- [x] §8.11. The [answer-object theorem](../../../../Silmaril/SSA/Krishnaswami/Model/AnswerObject/Thms.lean) preserves the noncommutative counterexample
  `evalBoth_not_mul_list` to using arbitrary answers.
- [x] §8.12. The pinned `EEC.Interp.validates_pure` uses the full
  interpreter. [Silmaril’s pure interpreter](../../../../Silmaril/SSA/ModelPurity/README.md)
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
  [Stored procedures](../ssa-higher-eec.md) take a parameter
  and the caller’s stoup. `Native.call_close` and `close_call`
  give β and η. `homPower` and `storedEquiv` recode both
  instruction interpretations without assuming a closed base.
  **Negative** `resume_no_pure_equivalent` forces a stored
  thunk in the relational model. In a signature with no pure
  instructions this term, which uses no primitive or loop,
  has no provably equal syntactically pure representative.
- [ ] §11.1 additions. Relations with reachability, powerset equivalence,
  relational EEC and model transport (`TypeModel.relEquiv_iter`). Preserve `not_inl_eqv_inr` and
  `not_inl_ceq_inr` under their signature restrictions. The EEC
  separation proof uses `Side.none`. Silmaril’s
  [relational uniformity](../../../../Silmaril/SSA/ModelPurity/Uniformity/Thms.lean)
  extends the EEC separation argument to a theory with uniformity.

## Completeness

- [x] §§9.1–9.2. `Eqv.iff_C`, `LEqv.iff_D_reg`, `LEqv.iff_D_lbl` and
  `complete_iff`. The [equivalences](../../../../Silmaril/SSA/Krishnaswami/Trans/Equivalence/Thms.lean) give both directions.
- [ ] §§9.3–9.4. Pure syntax quotient and computation quotient, Freyd laws,
  encoding/decoding inverses, interpretation of generators and
  `Syn.interp_eq`. Loop-state encoding requires uniformity.
- [x] §9.5. `Eqv.iff_interp`, `LEqv.iff_interp` and the ordinary Freyd
  variants (`Eqv.iff_interp_elgotFreyd` and `LEqv.iff_interp_elgotFreyd`). The [indexed](../../../../Silmaril/SSA/Krishnaswami/Complete/Complete/Thms.lean)
  and [ordinary](../../../../Silmaril/SSA/Krishnaswami/Complete/Freyd/Thms.lean)
  versions quantify over models in universe zero. The result concerns the
  two fragments with their indicated equations.
- [ ] **Open** λ_iter §7. Compare purity for uniformity with the SSA paper,
  graded effects including loop effects, linear data and function
  types beyond the stored procedures above. Later work on
  [graded iteration](https://github.com/hiloopai/silmaril-lean/pull/12371)
  distinguishes structural inference in the two fragments from
  semantic rules for EEC† loops. No full EEC completeness follows
  from §9.5.

## Lexical

- [ ] §§1–2.1. Distinguish the Ghalayini–Krishnaswami paper calculus
  from the two-effect lexical presentation. Upstream Lean admits `iter`
  in expressions and drops effect annotations on variables.
- [ ] §§2.2–2.4. (Rec), (E1), (W1–W3), (E2a–c), inherited congruence and
  semantic characterization. Check `Rgn.tr`, records, restrictions,
  concatenation, value/label substitutions and label renaming.
- [ ] §§2.5–2.6. Dead fix, Bekić, dinaturality, then (U), (NR), (Pres),
  (Dist), (Perm), (BW), (BW-rec), (DW), (Fuse a,b) and (DC1). Compare
  list rebracketing and precise non-jump hypotheses.
- [x] [Additional lexical derivations](../ssa-reorder.md).
  `Rgn.tr_lren_of_lsubst` specializes (E2b) to (E2c).
  `Rgn.wh_fuse_b'` proves (Fuse b′) with the inner group outside
  the distinguished parameter’s scope. `Rgn.wh_dc1_of_dead` proves
  (DC1) by splitting a joint fix and removing dead blocks.
- [ ] §2.7. (E3) expression and region rules separately. `Lex.Rules`,
  `Lex.RulesFix`, `Lex.RulesUni` give region equations including CFG β/η,
  codiagonal, uniformity and dinaturality. See the [rule and
  substitution comparison](../ssa-lex-equations.md). **Open**
  Reflection of inherited equality into the paper theory (§5.3)
  in general.
- [x] §5.3. `reflection_iff` reduces that converse to two
  properties of readback in the paper theory. `finite_value_iff`
  and `PureTree.inherited_iff` prove reflection on pure terms
  and regions with no pure instruction symbols and inputs built
  from zero, one, products and sums. Exits need no such restriction.
  For an effectful fragment allowing a cyclic tail, see
  [the word criterion](integration.md#let-family).
- [ ] §2.8. (Flat), (B1–B3), `LTm.tr_back`, `Rgn.back_tr`. Make the
  bijection on label leaves explicit. The later
  [sharing translation](https://github.com/hiloopai/silmaril-lean/pull/12383)
  binds case continuations and recursive entries once.
  `SSA.Sharing.back_size` is linear in the term and the
  exit interface, counting references at constant cost.

## Ordinary

- [ ] §§3.1–3.5. Blocks, scope, typed interface, derivation, non-flat example,
  (D1) domination and (D2) immediate-dominator tree. Keep the distinction
  between permitted successors and actual jumps.
- [ ] **Hand** §3.6. Compare Leißa–Griebler nesting with dominance.
  Check (P), (N-dom), (N1–N4), (N2′), (H1) and the nesting tree.
  Krishnaswami gives a hand proof. The [new nesting
  proofs](../ssa-nesting.md) supply `Flow.derives_iff_nesting`,
  `Flow.ancestry_bounds` and `Flow.hoist_nestingTree`, among others.
  Retain reachability and local freshness. The comparison with
  higher-order label passing remains separate.
- [ ] §§4.1–4.2. (R1) `reg_isStrict`, (R2) `strict_eqv`, (R4) `reg_der`,
  (R5) `reg_fv`, `reg_shrinkJ` and `exact_exact`. Match the actual
  normalization algorithm and typing to the paper's ANF and SSA algorithms,
  including the unstated accumulator equations.
- [ ] §4.3. (S1–S3), (H2–H3), sink and hoist, reachable (R3) and
  `reg_eqv_general`. `SRgn.eqv_of_reorder` assumes a typed
  `Prog.Reorder` of the shrunk erasures.
- [x] [Constructing the witness](../ssa-reorder.md).
  `SRgn.sameBlocks_iff_reorder` tests agreement of the unshrunk
  blocks after matching labels and binding types.
  `SRgn.reorderOfSameBlocks` constructs the reordering even
  across different nestings. `changed_eqv` and
  `changed_no_reorder` show that inherited equality alone
  does not give a reordering.
- [ ] §4.4. (DC2) restricted derivation and unreachable blocks, (DC3) dead
  pure bindings and thinning. **Open** Unused parameters, infeasible
  incoming edges and higher-order label passing (§5.7–8).
- [ ] §5.6. Record which choices change the comparison with flat SSA
  (nested values, payload binders, abort, exact label sets, minimal scopes
  and the distinguished entry).
