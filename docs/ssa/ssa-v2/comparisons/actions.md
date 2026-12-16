# Actions and executions

**Neel Krishnaswami** wrote the λ_lab specification, theory, proofs and Lean
development in *ssa-v2*. See the [notice][notice] for attribution and the
pin `80df7eaef18731316a51ccf036a32b6eb662b033`. Numbers below refer to
`lab-assertions-theory.md` and `lab-assertions-proof.md`. The proposal
is in `lab-assertions.md` §4.10. The implementation comparison also uses
`lab-assertions-lean.md` and the M entries of `concurrent/proofs-machine.md`.

## Result

**Exact framing (I9) makes nonblocking region exchange sound. It does
not make the equation derivable in every pinned sequential theory.**
[The example][exchange] satisfies I9 and registers every derivably typed
primitive swap. It separates semantic truth from syntactic derivability.

## Proof index

Unqualified new results belong to `SSA.ExecutionComparison`. The linked
port headers carry Krishnaswami's proofs. A frame here is held fixed.
[Concurrent agreement](../concurrent.md) also tests interference.

| Theory | Claim, assumptions and comparison |
| --- | --- |
| M0 §§2.1, 2.5 | [Restriction][restriction] unions nested binders. New [`Names.lift`, `sets`][names] use representatives fresh for a finite support of the map. The set-valued case additionally bounds **each** member's free names by the input and map. [`sound_lab`][lab] applies to the indexed tree interpretation. [`den_smul`][term], [`den_ren`][ren], [`den_subst`, `den_ssubst`][subst] give environment support, weakening, value substitution and stoup substitution by bind. The shallow model supplies equivariant pure operations and `Assn.smul_mem`. |
| M0 §§3.2–3.3 | [`Step.supports`, `Exits.supp_subset`][support] use no invention of free names (I8). Adding ghosts uses support of joins (W1). [`out_smul`][perm] requires equivariant steps. New [`Names.history`, `close`][names] choose names along finite or infinite paths against the **constructed** history and preserve restricted exits. The terminal configuration is permuted, preserving bottom, fault and blocking. `finiteHistory` preserves one prescribed result without I8. |
| M1 §§2.2–2.4 | [Trees][tree] are well-formed partial path labellings with pointwise order, bottom and chain suprema. `contMonad` has strict left bottom and continuity in both inputs. [Fixed-point induction and fusion][lfp], [least unfolding][dagger] and [iteration laws][laws] give `indexedElgotFreyd` over types. [Permutation laws][action], `smul_dagger` and new [`strength_smul`, `resume`][main] cover finite support and resumption after any bounded number of rounds. [Freeness](../../ssa-resumption-model.md) is a separate result. |
| M2 §§3.1, 3.4 | [`Machine.out`][out] gives faults priority. Inner `none` means possible divergence. Blocking contributes no result and can coexist with other runs. [One step][op], [exit composition][compose], [other endings][ends] and [representative transport][transport] yield new [`out_bind`, `halts_bind`][main]. Sequencing closes the continuation's exits under the prefix binders. For supported inputs and equivariant steps, I8 is needed for the outcome equation. [`Approximation.counted`, `mono`, `chain`][approx] preserve **length** for exits, faults and blocked runs. Chain members need one common finite support. |
| M2 §3.5 · false before repair | [`Inhale.temporary`, `observable`][inhale] use the heap machine with only inhale changed. Allocating and freeing agrees with returning unit on every heap. An unrestricted inhale may return that private name, distinguishing the two binds. The [corrected ghost step][ghost] binds new names and excludes capture by the state. |
| M3–M4 §§3.6–3.7 | New [`Names.frame_rep`][names] transports the owned postcondition between fresh representatives. [Partial and total bind][triple] and [framing][frame] require supported postconditions and no I8. Totality excludes **all** blocking and divergence. [`Agree.bind`][agree] additionally needs I8, support on both sides and the first prefix's triple to place intermediate exits in the continuation domain. |
| M5, M5↓, M6′ §§3.8–3.10 | [Invariant][iter] and new [`rounds_triple`, `exits_rounds`, `halts_rounds`][main] cover bounded rounds and finite endings. [`Diverges.rounds`, `LoopDiverges.diverges`][rounds] give the greatest round relation, including infinitely many silent returns. [`Agree.dagger`, `TripleTotal.dagger`][itagree] distinguish agreement from termination. The latter uses total rounds, a pure well-founded order with supported lower and full unions. [`Agree.dagger_unique`][unique] uses partial decreasing triples, supported lower unions, I8 and the unfolding equation. It permits an arbitrary supported exit continuation and needs no separate triple on the candidate solution. |
| M6 §§3.11–3.12 · repaired | New [`simulate`][main] instantiates [`SimHyp.out_eq`][sim] in every frame. Require invariant triples, total simulation and the one-round square. Reverse divergence needs either a single simulation outcome or a single first-body outcome and progress of the second body. [`Choice.simulation`, `countdown`, `lost_divergence`][choice] use actual empty-heap inhales. Repeated binary choices can continue forever. Choosing one natural bound first preserves the square but loses that run. This refutes the semantic implication. Deriving the old syntactic square is a separate question. |
| M10–M11 §§4.1–4.6 | [Behavior][behavior] observes nonempty outcomes with a frame/name bound, a singleton, or divergence alone/an unchanged-state return for nb, det, ro respectively. [`Psi` laws and `Nb.shrink`][holds] cover weakening, union, agreement, framing, bind, dagger and shrinking support for permutation-closed families. [Real generators][rules] need valid specs and the declared attributes. [Ghost generators][generators] use determinate exhale, functional observe and fresh new. [`Witness.read_at`, `behavioral`, `no_leaf`, `no_existential_leaf`][witness] distinguish read-only behavior from one identity-word tree. The two cell contents need different Boolean exits, so neither disjunction nor existential admits a common leaf, even allowing bottom. |

## M8 and the boundary of the refutation

- **Validity** (§§6.4–6.5, 8.2). [`LocalOutcomes.m8`][local] needs base soundness, I9, separate prefix preconditions, two nb grades and a continuation typed on the separated postconditions and frame. It swaps the bound arguments. It needs no independence relation or termination.
- **Derivability** (§8.2). In [`Exchange.I`][defs] both commands stop and preserve the balance. Keep the conservative grades and independent real actions of [`PrimitiveExchange`][pe]. [`exactFrame`, `independence`, `primitive`][exchange] prove locality, commutation before arbitrary supported continuations and registration of typed swaps. `loop_typed`, `commit_typed`, `done_typed`, `grade_nb` discharge M8's premises. `before_typed` and `after_typed` check both orders. `holds` proves their agreement and both triples.
- **Why the rules cannot prove it.** `shared.ax` admits every equation valid both locally and after reinterpretation in the balance machine. `registered` includes locally agreeing, derivably typed instances of the translated heap/havoc schemas. [`transfer`][transfer] replays every `Ref.Der` constructor. Only the partial parallel constructor translates to a silent loop, avoiding its machine-specific thread premise. The sequential test is unchanged. In the separating interpretation sealing bounds the loop, while looping first can diverge. Soundness there gives `underivable`. A theory adding further equations specific to the local machine may derive more.
- **Still open here.** The I3-only refutation in [`PrimitiveExchange`][pe] uses unbounded choice. Exchange under I3 restricted to total or finitely branching prefixes, general locality of inhale and extensions beyond W2 remain separate questions.

## Reproduce

[Public import examples][examples] exercise the repairs and counterexamples.

```sh
lake build --wfail Silmaril.SSA.ExecutionComparison.Examples
lake env leanchecker --fresh Silmaril.SSA.ExecutionComparison.Examples
make check CHECK_TARGETS=+Silmaril.SSA.ExecutionComparison.Examples
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[transfer]: ../../../../../Silmaril/Proofs/SSA/ExecutionComparison/Exchange/Transfer.lean
[local]: ../../../../../Silmaril/SSA/LocalOutcomes/Regions/Thms.lean
[pe]: ../../../../../Silmaril/SSA/PrimitiveExchange/README.md
[main]: ../../../../../Silmaril/SSA/ExecutionComparison/Thms.lean
[examples]: ../../../../../Silmaril/SSA/ExecutionComparison/Examples.lean
[defs]: ../../../../../Silmaril/SSA/ExecutionComparison/Exchange/Defs.lean
[exchange]: ../../../../../Silmaril/SSA/ExecutionComparison/Exchange/Thms.lean
[names]: ../../../../../Silmaril/SSA/ExecutionComparison/Names/Thms.lean
[approx]: ../../../../../Silmaril/SSA/ExecutionComparison/Approximation/Thms.lean
[inhale]: ../../../../../Silmaril/SSA/ExecutionComparison/Inhale/Thms.lean
[witness]: ../../../../../Silmaril/SSA/ExecutionComparison/Witness/Thms.lean
[choice]: ../../../../../Silmaril/SSA/ExecutionComparison/Choice/Thms.lean
[restriction]: ../../../../../Silmaril/SSA/Krishnaswami/Nom/Restriction/Part3/Thms.lean
[lab]: ../../../../../Silmaril/SSA/Krishnaswami/Lab/Sound/Thms.lean
[term]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Term/Thms.lean
[ren]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Ren/Thms.lean
[subst]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Subst/Thms.lean
[tree]: ../../../../../Silmaril/SSA/Krishnaswami/Tree/Basic/Thms.lean
[action]: ../../../../../Silmaril/SSA/Krishnaswami/Tree/Action/Thms.lean
[lfp]: ../../../../../Silmaril/SSA/Krishnaswami/Dom/Lfp/Thms.lean
[dagger]: ../../../../../Silmaril/SSA/Krishnaswami/Tree/Dagger/Thms.lean
[laws]: ../../../../../Silmaril/SSA/Krishnaswami/Tree/DaggerLaws/Thms.lean
[rules]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/RulesStep/Thms.lean
[generators]: ../../../../../Silmaril/SSA/Krishnaswami/Ghost/Triples/Thms.lean
[ghost]: ../../../../../Silmaril/SSA/Krishnaswami/Ghost/Step/Defs.lean
[out]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Defs/Defs.lean
[support]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Support/Thms.lean
[perm]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Equivariant/Thms.lean
[op]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Op/Thms.lean
[compose]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Compose/Thms.lean
[ends]: ../../../../../Silmaril/SSA/Krishnaswami/Run/ComposeEnd/Thms.lean
[transport]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Transport/Thms.lean
[triple]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Triple/Thms.lean
[frame]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Frame/Thms.lean
[agree]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Agree/Thms.lean
[iter]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Iter/Thms.lean
[rounds]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Rounds/Thms.lean
[itagree]: ../../../../../Silmaril/SSA/Krishnaswami/Run/IterAgree/Thms.lean
[unique]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Unique/Thms.lean
[sim]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Sim/Thms.lean
[behavior]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Behave/Defs.lean
[holds]: ../../../../../Silmaril/SSA/Krishnaswami/Run/Holds/Thms.lean
