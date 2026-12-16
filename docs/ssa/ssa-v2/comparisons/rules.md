# Rules of λ_lab with assertions and threads

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Section numbers refer to
`notes/lab-assertions.md` (base), `lab-assertions-theory.md` (theory),
`lab-assertions-issues.md` (issues), `concurrent/syntax.md` and
`concurrent/proofs-syntax.md` (threads). [Krishnaswami][port] contains
the pinned rules and proofs. [RuleCorrespondence][api] contains new
Silmaril proofs in `SSA.RuleCorrespondence`. The two rule systems are
`SSA.Ref.Der` and `SSA.Ref.CDer`. A semantic equation alone does **not**
establish derivability in either system.

## Common language and assumptions

| Source claim | Interpretation and limits |
|---|---|
| §§1–2, 3.1–3.3, S1. Well-formed values, regions, labels and specifications | `Sig` separates pure and effectful instructions. `Tm .pure`, `RTm`, `CTm` index variables by type and scope. One stoup can hold an entire record of exits. `Spec.G` supplies a ghost argument. Logical witnesses range over signature types. Arbitrary additional logical sorts require extending the signature. [Erasure][syntax] is partial, even for well-typed terms. |
| E1–E5. Entailment, substitution, separation and equality | [Assn][assn] uses equivariant families of sets, pointwise inclusion and Boolean set operations. `emp` is a singleton. E1 follows by inclusion, E2 by `Entails.substS`, E3 by equality substitution, set operations, [star laws][star] and `exists_adjunction`. E4 uses [VEqv.sound][veq] and model equality. E5, [cell_unique][derived], preserves the second frame in the standard heap. |
| E6–E7. Freshness and framing a pure test | `Assn.fresh_substS` uses support inclusion, hence gives an entailment. `and_pure_star` moves a state-independent test across separation. `Assn.supp_fam` bounds family support by the environment. Nominal restriction, fresh binders, triples and bind use finite support. [Logical tests][resources] interpret precision, functionality, availability, room and strict exactness. |
| Theory §0.5, §§6.1–3. I0–I8, W1–W2 | [Spec.Valid][step] requires nonempty success on every specified framed input, a preserved frame, the postcondition and bounds on free and newly bound names. This is local to the precondition. `ReadOnly` and `Deterministic` constrain successful steps. [Der.sound][sound] needs equivariance, no invention, support of a join equal to the union (W1), compatibility after fresh renaming (W2), valid specifications and valid region axioms. Purity uses the given model. Independence and havoc exchange need evidence for the particular actions. |
| F1–F6. Order, sequence, join, iteration, argument equality, predicates, change of precondition | [EffAlg][judge] requires only the implications used for soundness. [BaseStructure][base] adds order, substitution, framing and representation hypotheses where needed. [CEffAlg][eff] includes substitution and predicate invariance, the ordered monoid and join laws, star unfolding, generator congruence and frame/consequence. The standard effect tables use read-only, deterministic and nonblocking predicates. The richer action-set and regular-expression proposals, including `real` and independence, go beyond `Fx`. |
| F7–F9. Parallel effects and impossible inputs | `par_seq` bounds the child alongside the parent's extended continuation. [Std.eff][stdeff] uses conjunction for sequence, join and parallel. Fork, detach, newlock, release and destroy have only nonblocking. Join and either acquire have none, including whole-share acquire. **Conflict** `inhale_not_le_one` refutes F9 with unconditional F5 at bottom. **Repair** [pred_le_iff][guard] characterizes downward closure in the later algebra by satisfiability. |

Threaded §3.13 leaves proof systems for entailment and effect order as parameters.
The pinned systems take semantic premises. Closed token formulas have
their own syntax in the standard instance.

## Threaded judgements

| Source claim | Evidence and qualifications |
|---|---|
| §§3.4–3.10. Label and region typing | [SubD][judge] reverses entry entailment and weakens the effect, componentwise for products. [CDer][thread] types stoup, projections, pair, top, abstraction, jump, value/product lets, case/abort and both stoup lets. The jump accounts for the exit grade. Partial fix checks an invariant. Total fix uses an equivariant well-founded decrease. Forgetting totality is one-way. |
| Operations, ghosts and effects | `opFresh` strengthens the framed postcondition only for a fresh specification. Exhale requires determinate removal, observe a functional witness, total inhale availability at every environment and state. New binds a name fresh for the environment. Refill and fresh-inhale total rules occur only in the base calculus. `roInv` retains a predicate of the read-only owned part inside the frame. Equality-based effects use the inner flag, a typing in the requested mode and a partial typing of the other side. |
| §§1.6, 3.11. Formulas, IDs, fractions | [ThrModel][model] supplies name embeddings, formula meaning and level. A family has one level. Its assertion has no obligation token. Fractions add up to at most one, agree on the formula and permit at most one held share. [handle_iff, cell_iff][tokens] require pointwise formula identity. **Counterexample** `equivalent_bodies` distinguishes emp from emp ∗ emp at the same level in both tokens. Plain and held cells carry no precision proof. `Std.thr_precise` proves precision in the standard instance. |
| Fork, join and detach | Fork transfers precise ownership, sets the child's level from the result formula, starts it with no held obligations and gives the parent a fresh handle. Partial child exit allows any obligation set. Total transfer excludes held cells and the child must discharge its obligations. Join consumes the handle and receives resources. It binds no value. Detach requires every possible result part to be empty. |
| Newlock, acquire, release and destroy | Creation deposits a precise invariant and issues the whole share. Acquire takes the invariant, marks the share held and inserts the level. Release restores the invariant and removes the level. Total deposits exclude held cells. Total join and both acquires require a level below the thread and every outstanding obligation. Destroy takes the whole plain share and returns the invariant. [Closed pool rules][closed] require the stated model, locality and effect-transfer hypotheses. |
| S2–S5, S10, S13 | [CDerOn][meta] restricts one positive family of typings and equations. `law` requires derivable side judgements and both partial typings. `cDer_iff_on` admits all rules. Renaming and weakening specialize `CDer.subst` with substitution-closed laws. `cDer_iff_noFrame` needs frame closure. [Std.MetaAx][metaax] discharges both closures. [NoThen][then] adds sub-effect and, when transferring effects, equation regrading. S4 needs [separate restrictions][j]. |
| S6. Invert by former | [cDerOn_iff_gen][gen] admits all generating rules and excludes `roInv` and both equality-based effect rules. Leaves combine one [former step][inv] with mode, narrowing and consequence/subtyping. Regions can use disjunction, existential and bottom, labels meet and existential. Keep this tree for fresh binders and stoup lets. [tags][tags] covers every former, including empty records and both modes. [fork_transfer, newlock_transfer][invert] show that **one** inhabited input forces global precision and the total transfer condition even without rule exclusions. |
| §3.12, S14 | [CDer.spawn, par, parObs][spawn] derive fork/detach and fork/stoup-let/join. `spawn` takes an empty result formula. `par` is partial. `parObs` retains the parent's obligation token and requires the level bound. The bounds use `detachAny` and `joinAny` outside the ID binder. |

### Typing preservation

* S7 [β][beta] preserves mode and bound for value lets and injections
  under the S6 restrictions. Label projections keep their entry type.
  Stoup and fix contractions use substitution-closed laws and may
  return unrestricted derivations. Fix gives partial mode. Arrow β
  uses `WkBound` and preserves predicates, possibly changing the effect.
  [Std.MetaBeta][stdbeta] supplies `eff_wkBound` and `eff_leEnv`.
* [η][eta] at zero needs no endpoint typing. Top contracts, and products of
  labels expand given projection and pair rules. Pinned arrow contraction
  gives bottom or the typing. Expansion needs application, abstraction
  and a representing effect. [Revised arrow contraction][reta] covers
  bottom with F9 and all label formers admitted. The [pinned extensions
  and counterexamples][syntax] distinguish product labels from values.
* `MetaLawLeft` contracts observe, unused new and available cancellation.
  `MetaLawWeaken` handles both directions of exhale weakening.
  `MetaComm` and `MetaCommExhale` prefix the exchanged generators to
  the old bound. Availability in total mode, determinacy of exhale,
  admission of the new rules and `LeEnv` where specified matter.
  New-to-inhale and fork/join expansion can fail. [Judgements][j] tracks
  the remaining S7 cases, S8 lifting, S9 reflection and S12 erasure.
  S11 in the threaded numbering concerns effect preservation.

## Base equations and soundness

| Base §4, theory §§1.9, 6 | Checked interpretation |
|---|---|
| §§4.1–6. Equality, structural rules and control | `EqReg` and `EqLab` require both partial triples and agreement in every fixed frame. Effects can be erased for equality. [Der][rules] includes congruence under the appropriate entry, branch or action predicate, β/η, rewriting valid where the precondition is inhabited, fix β/naturality/diagonal, uniqueness and simulation. Equivalence is on safe terms. The extra base `par` constructor has **no** congruence rule. |
| §4.11. Derived control and record equations | [branch_left/right, dead_block, arrow_ext][control] use explicit endpoint typings. [record_meet, record_ex][records] derive equations for nested records with effect substitution and no replacement in premises crossing a binder. [label_meet_iff, label_ex_iff][labels] need neither restriction semantically. |
| §§4.6, 4.11. Uniformity and simulation | `fixSim` takes a total change of entry, a commuting square and either deterministic change or deterministic first and nonblocking second round. Pure change at unit grade suffices. With a decreasing first body, [variant_sim][labels] allows partial terms. [square_iff, derive_variant][sim] derive the equation by uniqueness with explicit typings for stoup-β contractions. |
| §§4.7–8. Heap equations | [HeapRule][heap] adds six cell laws, disjoint-action exchange, four ghost representations and three havoc laws to the empty axiom field of `Std.specs`. [heap_valid, base_sound][valid] discharge each on `RTm`, using both partial triples. [bind_agreeNom][prefix] transfers agreement of permitted prefixes to arbitrary supported base tails. [ResourceLaws][resources] supplies fixed-frame refill and overwrite and treats general I5 separately. |
| §§4.7–11. Local optimizations | [read_from_post, same_via_refill, alloc_free_via_new][recover] recover three schemas using the ghost equations. Allocation needs the location-context typing. [after_action][derived] with `read_cell`, `written_cell` or `allocated_cell` propagates values into later reads. `write_back_effect` keeps the original mode. `dead_read` hides the contents existentially. `across` uses the cell in the frame. |
| §§4.9–11. Havoc and liveness | [Up-to introduction/use][labels] is semantic. For derivations use [restricted stoup substitution][base], [useAfter][use], [derive_label_use, ignores_weaken][reset] and [reset idempotence][resources]. `dead_store` requires the continuation equation for **every possible** cell value under the same frame. `dead_store_jump` constructs it at a reset exit. General syntactic fix-ignores remains open. |
| §§4.10–11. Effects and refinement | `discard`, `duplicate`, `commuteRo`, `replace` and `det` have the typing and effect tests in [Der][rules]. [choice_iff][choice] proves exactly both triples and inclusion of returns and possible divergence. `AgreeReg.det` upgrades inclusion with nonblocking implementation and deterministic specification. One-way simulation by choice in the base derivation system remains a proposal. |
| Theory §§6.1–3, 6.6. Guarantees and old rules | `TripleTotal` additionally excludes divergence and blocking. Read-only gives divergence alone or a unique return with unchanged state. Determinism gives one outcome. `HoldsL` checks each requested predicate and restricts reachable exits to those carrying it. [validReg_iff_probes, validLab_iff_probes][probe] prove the converse test **given the ordinary triple**. [uniform_pair, uniform_region, uniform_label, uniform_fix, uniform_fix_total][grades] recover the earlier uniform grades, including iteration followed by the exit. |

The [comparison of issues §§3–4][designs] separates two design choices. Unary fix under a stoup
let preserves the denotation and both typing modes. Giving inhale access
to all state names strictly enlarges its step relation. Compatible witnesses
then suffice without W2, but `frame_name` can return an external address
that fresh generation cannot return. A full alternative machine and its
laws remain research questions. Issues §§1–2 concern effectful substitution
and lifting. See [base refinements][b] for the assumptions and unresolved
cases. Neither stoup substitution nor equation lifting is assumed here.

## Check the public API

[Tests][client] derives allocation/free before return, checks the formula
counterexample and inspects the admission premise and step index of all
123 base and 116 threaded rule constructors.

```sh
lake --wfail build +Silmaril.SSA.RuleCorrespondence.Tests
lake env lean -DwarningAsError=true Silmaril/SSA/RuleCorrespondence/Tests.lean
# Replay the public and proof modules from their imports.
find Silmaril/SSA/RuleCorrespondence Silmaril/Proofs/SSA/RuleCorrespondence -name '*.lean' |
  sed 's,\.lean$,,;s,/,.,g' |
  lake env xargs -n1 sh -c 'SILMARIL_REPLAY_MODULE="$1" lean tools/compiler-explorer/Replay.lean' _
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[j]: ../concurrent.md#judgements
[b]: ../assertions.md#refinement
[resources]: resources.md
[syntax]: ../../ssa-concurrent-syntax.md
[base]: ../../ssa-base-structure.md
[port]: ../../../../../Silmaril/SSA/Krishnaswami
[assn]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Assn/Defs.lean
[star]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaStar/Thms.lean
[step]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/RulesStep/Defs.lean
[sound]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Thms.lean
[judge]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Judge/Defs.lean
[eff]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/EffAlg/Thms.lean
[stdeff]: ../../../../../Silmaril/SSA/Krishnaswami/Std/Eff/Thms.lean
[thread]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/Rules/Thms.lean
[model]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/Model/Defs.lean
[closed]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/Closed/Thms.lean
[meta]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaRules/Thms.lean
[metaax]: ../../../../../Silmaril/SSA/Krishnaswami/Std/MetaAx/Thms.lean
[then]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaThen/Defs.lean
[gen]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaGen/Thms.lean
[inv]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaInv/Thms.lean
[spawn]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaDerived/Thms.lean
[beta]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaBetaLab/Thms.lean
[stdbeta]: ../../../../../Silmaril/SSA/Krishnaswami/Std/MetaBeta/Thms.lean
[eta]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaEta/Thms.lean
[rules]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[api]: ../../../../../Silmaril/SSA/RuleCorrespondence/Thms.lean
[client]: ../../../../../Silmaril/SSA/RuleCorrespondence/Tests.lean
[derived]: ../../../../../Silmaril/SSA/RuleCorrespondence/Derived.lean
[tokens]: ../../../../../Silmaril/SSA/RuleCorrespondence/Tokens.lean
[tags]: ../../../../../Silmaril/SSA/RuleCorrespondence/Formers.lean
[invert]: ../../../../../Silmaril/SSA/RuleCorrespondence/Inversion.lean
[control]: ../../../../../Silmaril/SSA/RuleCorrespondence/Control.lean
[records]: ../../../../../Silmaril/SSA/RuleCorrespondence/Records.lean
[labels]: ../../../../../Silmaril/SSA/RuleCorrespondence/Labels.lean
[sim]: ../../../../../Silmaril/SSA/RuleCorrespondence/Simulation.lean
[heap]: ../../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[valid]: ../../../../../Silmaril/SSA/RuleCorrespondence/Heap.lean
[prefix]: ../../../../../Silmaril/SSA/RuleCorrespondence/Prefix.lean
[recover]: ../../../../../Silmaril/SSA/RuleCorrespondence/Recovery.lean
[reset]: ../../../../../Silmaril/SSA/RuleCorrespondence/Reset.lean
[choice]: ../../../../../Silmaril/SSA/RuleCorrespondence/Choice.lean
[probe]: ../../../../../Silmaril/SSA/RuleCorrespondence/Continuation.lean
[grades]: ../../../../../Silmaril/SSA/RuleCorrespondence/Grades.lean
[designs]: ../../../../../Silmaril/SSA/RuleCorrespondence/Designs.lean
[guard]: ../../../../../Silmaril/SSA/KrishnaswamiRevised/Compatibility/Concurrent/Thms.lean
[reta]: ../../../../../Silmaril/SSA/KrishnaswamiRevised/Conc/MetaEta/Thms.lean
[use]: ../../../../../Silmaril/SSA/RepresentationHavoc/Actions/Thms.lean
[veq]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Beta/Thms.lean
