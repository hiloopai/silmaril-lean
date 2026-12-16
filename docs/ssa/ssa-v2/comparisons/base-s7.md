# S7 · One-sided typing in the base calculus

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Compare
`notes/lab-assertions.md` §§4, 6.1 (S7), `notes/lab-assertions-theory.md`
§§1.8, 8.3, `notes/lab-assertions-proof.md` §1.8 and `lean/SSA/Ref/Sound.lean`.
The theory argues for restricted forward β, including partial unfolding.
The note proposes further eliminations of typing premises. The proofs and
corrections below are Silmaril extensions. Neither the pinned rules nor the
[threaded index](rules.md#typing-preservation) change.

**Decision.** With the standard effects, all five root value β
contractions, both projection directions and the four forward heap
representations preserve even total typing with active read-only invariance.
So does head observation under the original contracts. The reverse value
and observation rules fail. Without read-only invariance, fix naturality
works both ways even in total mode. Diagonal here yields partial mode in both
directions. Of the four heap representations, total exhale-to-free requires
care. A fused refill can be total when its inhale alone is impossible to
type totally. Exact grade transfer cannot create the missing total typing.

## Reading the index

* **D** names constructors of [`SSA.Ref.Der`][der]. **H** names
  [`SSA.RuleCorrespondence.HeapRule`][heap]. Arrows follow the printed
  equality, including for η. All names in the last column without a
  qualifier refer to [`SSA.BaseS7`][api] unless identified as constructors.
* **Both** preserves the input mode (partial or total), stoup, precondition
  and *identical* region grade or all label entries. **Partial** keeps those
  refinements and grades, returning partial even from total. **Fails** means
  the indicated counterexample excludes every grade in the indicated modes.
  **Open** means no one-sided decision here in either mode, at any specified
  grade. It does not assert independence. **Premise** means the rule uses
  explicit evidence. **—** means no such rewrite test.
* Default input is `BaseStructure.On T (HeapTypicality.effects N) Standard.NoInv`
  on `Std.model N` with decidable equality and infinitely many names. This
  excludes `roInv` throughout. `Regular` also excludes both `eqEffect` rules.
  Outputs are unrestricted `Der` unless stated. D uses arbitrary contracts
  T where supported by the cited lemma. H fixes T to `baseSpecs N`.
  “All” permits every input rule. Conditions on a row apply in addition
  to the indicated typing. Equation conclusions have no totality or grade.

## Control and ghosts

Here **B** abbreviates [`SSA.BaseStructure.Standard`][standard],
**X** [`SSA.BasePreservation.Expansion`][expand],
**R** [`SSA.BasePreservation.RootBeta`](base-root-beta.md) (#12669)
and **C** [`SSA.BasePreservation.Coarse`](base-coarse-observe.md) (#12665).

`R.ValueStep.contract` covers `.value` (the four value binders
of `RegBeta`, with `valueHead`) and `.arrow`. In reverse,
`R.Test.step`, `R.Test.total` and `R.Test.no_typing` exhibit an
`Fx.one` total reduct under `Std.specs` and rule out the corresponding
redex under **any** contracts, effect algebra, exit and inhabited input.
`let_reverse` gives a regular reduct in a one-variable context.

For generic effects,
[BaseStructure][struct] gives `reg_beta` and `lab_beta` under `Structural`
and regular input. `arr_beta` also needs `ArrowBounds` and gives an effect
whose meaning is bounded. `arr_beta_exact` needs order reflection.
`fix_beta_total` closes the variant existentially without transitivity.

| Index | Constructors | Left → right | Right → left | API and conditions |
|---|---|---|---|---|
| D | `letBeta` `prodBeta` `sumBetaL` `sumBetaR` `arrBeta` | Both, all | Fails both | `R.ValueStep.contract`. Reverse by `R.Test.no_typing` at `R.Test.Form.let_/pair/inl/inr/arrow`, respectively. |
| D | `andBeta1` `andBeta2` | Both, all | Both, all | `R.project`, `R.expand` with `LabBeta.fst/snd` and `R.projection`. See also `R.pair_iff`. |
| D | `stoupBetaReg` `stoupBetaLab` | Both | Both | `B.reg_beta`, `B.lab_beta` with `.slet`, `X.expand_reg/expand_lab`. See boundaries below. |
| D | `fixBeta` | Both | Open | `B.lab_beta` with `LabBeta.fix`. |
| D | `fixNat` | Both | Both | `naturality`, `expand_naturality`. |
| D | `fixDiag` | Partial | Partial | `diagonal`, `expand_diagonal`. Total-to-total open both ways. |
| D | `fixUnique` | Premise | Premise | Lowered body, well-founded equivariant order, partial loop and competitor's unfolding equation. |
| D | `fixSim` | Premise | Premise | Two round typings, total mediator, round equation, determinism/nonblocking test and both partial endpoints. |
| D | `andEta` | Open | Both, all | `Der.pair` applied to `Der.fst` and `Der.snd`. |
| D | `topEta` | Both, all | Both, all | `Der.top`, `unused` and uniqueness of the top entry constructor. |
| D | `arrEta` | Open | Both, regular | `arrow_expand` returns a regular typing. |
| D | `zeroEta` | Both | Both | `zero` uses the zero-typed value alone, with any mode and grade. |
| D | `prodEta` `sumEta` `rewrite` | Open | Open | Substituted bodies. Rewrite assumes value equality on inhabited inputs. |
| D | `observeLaw` | Both, all for `Std.specs` | Fails both for `Std.specs` | `C.contract` uses functionality and enabledness. `C.contract_unit` infers both. `C.reverse` refutes expansion even with both conditions, for every effect algebra. For arbitrary T use `observe` under `NoInv`. |
| D | `inhaleExhale` | Both | Both | `cancel`, `insert` require availability and unit-family determinacy. |
| D | `exhaleInhale` | Both | Both, all | `havoc`, `insert_havoc` require pointwise subsingleton contents and a separated frame. |
| D | `havocIdem` `havocAbsorb` | Both | Open | `absorb` uses entailment (reflexive for idempotence) and determinacy of the inner assertion. See also [havoc typing][havoc]. |
| D | `newInhale` | Fails both | Both, all | [#12660](base-inhale-new.md), `SSA.BasePreservation.Generation.Test.reverse` and `Generation.head` for `Std.specs`, location and empty heap. |
| D | `ghostAssnInhale` `ghostAssnExhale` `ghostAssnObserve` | Both, all | Both, all | `Ref.Assn.ext` identifies assertions with identical meanings. |
| D | `newDiscard` `newInhaleExhale` | Open | Open | Unused fresh binder, or fresh availability and determinate removal. Ordinary cancellation assumes availability everywhere. |
| D | `exhaleWeaken` `inhaleInhale` `exhaleExhale` | Open | Open | Entailment and determinacy for weakening, independent families for exchange, both determinate for removal. |
| D | `newCommOp` `newCommInhale` `newCommExhale` `newCommObserve` `newCommNew` | Open | Open | Reordering binders with the specified renaming. |
| D | `discard` `duplicate` `commuteRo` | Open | Open | Separate read-only producer typings, total for discard. |
| D | `det` | Premise | Premise | Partial nonblocking and deterministic bounds plus choice equation. |
| D | `replace` | Open | Open | For the **printed** rule with a separate caller typing see [#12679](https://github.com/hiloopai/silmaril-lean/pull/12679). The columns refer to the Lean constructor. Exact input, total nonblocking producer with fresh exit, no choice, surjectivity and frame. [Last-rule criteria](base-inhale-new.md) use additional caller evidence. |

[Unrestricted stoup contraction](../../ssa-base-structure.md) fails by
`SSA.BaseStructure.Read.region_failure/label_failure`.
[Expansion](base-invariant.md) fails by
`SSA.BasePreservation.Invariant.no_region/no_label`. For embedded programs
use [Tightening](base-total-exits.md) and its `contract_reg/contract_lab`
and `expand_reg/expand_lab`. For nested rewrites consult
[Contract](base-contextual-beta.md), [Extract](base-stoup-expansion.md)
and the [parallel-head test](base-par-beta.md). Under `Std.specs`, `R.InParallel.retype`
and `R.InParallel.tree` cover value contractions through nested parallel
nodes. `R.Test.beside` refutes expansion in either thread. None of these
results authorizes replacing an arbitrary subterm in a total proof.

## Standard heap

`Std.specs.ax` is empty. The public extension `baseSpecs` uses the
same instructions and adds schemas guarded by **both semantic partial
typings**. [`RuleCorrespondence.derive`][derive] applies a schema *after*
constructing the missing syntactic typing. `Der.eqEffectReg` then restores
the requested grade. Its first premise already has the requested mode.

For the four §4.8 representations, [`action`][api] takes the `Move`
from the instruction to its ghost spelling and allows **all** input rules.
At the instruction it reconstructs the ghost typing and restores the grade
before reapplying any `roInv`. At `eqEffectReg` it composes the old
effect witness with the new equation. In reverse use `move` with
`NoInv` and the indicated guard. The [composition client][composed]
feeds the result of `R.ValueStep.contract` directly to `action` or
`C.contract_unit`, keeping the equation table fixed in each example.

| Index | Constructors | Left → right | Right → left | API and conditions |
|---|---|---|---|---|
| D | `ax` | — | — | Arbitrary specification equation under substitution and frame. No generic syntactic typing conclusion. |
| H | `read` | Both | Open | `read`, known cell in a subheap. The value witness agrees by `Std.ptValF_functional` (E5). |
| H | `writeSame` | Both | Both, all | `write_same`, `insert_write`, same cell condition. |
| H | `readObserve` | Both, all | Both | `Move.readObserve/observeRead`. `read_observe` also gives a regular iff. |
| H | `freeExhale` | Both, all | Partial, guarded total | `Move.freeExhale/exhaleFree`. In total mode require the tail does not start with inhale. Unguarded total fails. |
| H | `writeRefill` | Both, all | Both | `Move.writeRefill/refillWrite`, unused unit results. [Room and total refill][room]. |
| H | `allocNew` | Both, all | Both | `Move.allocNew/newAlloc`. Fresh allocation and [fresh room][room]. |
| H | `havocFree` `havocWrite` | Both | Open | `strip_cell` with the indicated schema. `strip_havoc` alone yields `Fx.none` without an equation. |
| H | `writeWrite` `allocWrite` `allocFree` `writeFree` `writeHavoc` | Open | Open | [Two-typing validity][valid]. No additional redundancy assertion in S7. |
| H | `commute` | Open | Open | Two instruction preconditions on separated subheaps. [General independence](#independence-of-the-two-commute-typings) is proved with a different choice contract. The open columns concern only fixed `baseSpecs`. |

### Independence of the two commute typings

**The commute premises are independent in the general calculus.** Section 4.1 asks for partial typing at *some*
grade. Section 4.7 requires independent actions with separated initial
preconditions. Neither order's typing follows uniformly from the other
and these premises. See [`SSA.BaseS7.Commute`][commute] and the
[client][exchange-test] that refutes each implication for natural-number
names, with the actual binder swap. The proofs work for any infinite
name type with decidable equality.

[The example][exchange-defs] retains the standard machine, the four
mandatory §1.1 heap contracts and their freshness flags. Only the
additional choice action's contract changes. Its ghost selects one of
two valid specifications. Given one zero cell at `a`, choice promises
nothing about the result heap. Given that cell and a disjoint zero cell,
it promises the same two-cell predicate. The machine leaves the heap
unchanged in both cases. The initial heap is the singleton at `a`.
Allocation needs only the empty heap. The continuation ignores both
results and frees `a`.

| §4.7 instance | Typed order | Order with no typing |
|---|---|---|
| `f = alloc, g = ch` | Left | Right |
| `f = ch, g = alloc` | Right | Left |

* `inhabited_input`, `separate` and `orientations` verify the singleton,
  both splits and the two instances of `CellRules.Rule.commute`.
  `total` uses the new cell to select the stronger choice specification.
  `independent` gives either mode at `Std.actFx .ch` (nonblocking only)
  and excludes even an existential grade in the swapped order.
* [`no_typing`][exchange-proof] excludes every exit refinement, mode,
  grade and effect algebra for choice first. On a subheap of the
  singleton, only the weak instance is possible. It leaves no key in
  the frame and admits the empty heap as a post-state. Allocation can
  then supply a key distinct from `a`, leaving free without its cell.
  Induction on unrestricted `Der` preserves this obstruction through
  framing, read-only invariance, existential witnesses and effect rules.
  `any_equations` allows the region equation table to vary arbitrarily.
* `valid` and `sound` validate the contracts and the full heap table,
  using [`CellRules.commute`][exchange] with `LocalOutcomes.standard_i9`.
  `original` totally types choice first with `Std.specs`. Its soundness
  supplies the second **semantic** triple for the modified table.
  `equation` derives exchange there and `equal` gives framed agreement.
  This is a syntactic obstruction. It supplies no faulting execution
  or independence result for the fixed `baseSpecs` table.

## Rules without an independent root rewrite

Here the direction columns distinguish structural evidence from
elimination of a typing premise. An equality premise alone gives no
syntactic total typing or grade. The base `par` constructor is included
even though there is no base fork, join or parallel congruence constructor.

| Index | Constructors | Left → right | Right → left | Role in D |
|---|---|---|---|---|
| D | `stoup` `fst` `snd` `pair` `top` `lam` `sletLab` `subLab` `narrowLab` `meet` `exLab` `frameLab` `thenLab` | — | — | Label typing, both modes, grades on entries. |
| D | `fix` `fixTotal` `forgetLab` | — | — | Partial loop, total variant, total-to-partial. |
| D | `app` `let_` `letpair` `op` `opFresh` `case` `abort` `sletReg` `conseq` `narrowReg` `or` `exReg` `bot` `frameReg` `subEffectReg` `thenReg` `roInv` | — | — | Region typing, both modes. The grade belongs to the judgment. |
| D | `inhale` `par` `exhale` `observe` `new` `forgetReg` `inhaleTotal` `refillTotal` `newInhaleTotal` | — | — | First two partial, next three either, forget totality, last three total. |
| D | `eqEffectReg` `eqEffectLab` | Premise | Premise | Transfer a partial bound to an already typed term of either mode. |
| D | `reflReg` `reflLab` `botEq` | Both | Both | Identity or impossible precondition (`Der.bot` and `Fx.one_le`). |
| D | `symmReg` `transReg` `conseqEq` `narrowEq` `orEq` `exEq` `frameEq` `effEq` `symmLab` `transLab` `subEq` `narrowEqLab` `frameEqLab` `effEqLab` | — | — | Structural closure of equations. |
| D | `congFst` `congSnd` `congPair` `congLam` `congFix` `congSletLab` `congApp` `congLet` `congLetpair` `congOp` `congCase` `congSletReg` `congInhale` `congExhale` `congObserve` `congNew` | — | — | Congruence from subequations under the written value, contract and family premises. |

## Proofs and reproduction

[Loop factorization][loop] separates the parameter from the recursive
argument. [Diagonal][diag] combines invariants by meet and existential
closure after erasing grades, then recovers the entry effects from the
equation. [Cancellation][cancel] can vary the unused inhaled witness
without changing the tail's family. This recovers standalone availability
even when the tail used the canceled exhale's room.

In contrast, [`adjacent_refill` and `no_free_refill`][obstruction] fix
the address. The first gives a regular total derivation with inhabited
input. The second rules out every total derivation after replacing exhale
by free, for any effect algebra, exit, tail and inhabited precondition.
A heap already containing the key contradicts standalone availability.
The [public client][client] also proves partial typing for that same program.

```sh
root=Silmaril.SSA.BaseS7.Thms
exchange=Silmaril.SSA.BaseS7.Commute.Thms
lake build --wfail +$exchange +$root +Silmaril.SSA.BasePreservation.RootBeta.Thms +Silmaril.SSA.BasePreservation.Coarse.Thms
lake env lean -DwarningAsError=true tests/ssa/base-s7/Composition.lean
lake env lean -DwarningAsError=true tests/ssa/base-s7/Client.lean
lake env lean -DwarningAsError=true tests/ssa/base-s7/Commute.lean
lake env lean -DwarningAsError=true tests/ssa/base-s7/Audit.lean
lake env leanchecker --fresh $root
lake env leanchecker --fresh $exchange
make check CHECK_TARGETS="+$root +$exchange"
```

The audit compares the tables with the imported inductive constructors
and checks the transitive axioms of imported SSA declarations. Inventory
coverage does not settle rows marked open.

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BaseS7/Thms.lean
[der]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[heap]: ../../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[valid]: ../../../../../Silmaril/SSA/RuleCorrespondence/Heap.lean
[derive]: ../../../../../Silmaril/SSA/RuleCorrespondence/Derived.lean
[standard]: ../../../../../Silmaril/SSA/BaseStructure/Standard/Thms.lean
[struct]: ../../../../../Silmaril/SSA/BaseStructure/Thms.lean
[expand]: ../../../../../Silmaril/SSA/BasePreservation/Expansion/Thms.lean
[havoc]: ../../../../../Silmaril/SSA/ResourceLaws/Derivation/Thms.lean
[room]: ../../../../../Silmaril/SSA/ResourceLaws/Write/Thms.lean
[loop]: ../../../../../Silmaril/Proofs/SSA/BaseS7/Loop.lean
[diag]: ../../../../../Silmaril/Proofs/SSA/BaseS7/Diagonal.lean
[cancel]: ../../../../../Silmaril/Proofs/SSA/BaseS7/Cancel.lean
[obstruction]: ../../../../../Silmaril/Proofs/SSA/BaseS7/Obstruction.lean
[client]: ../../../../../tests/ssa/base-s7/Client.lean
[composed]: ../../../../../tests/ssa/base-s7/Composition.lean
[commute]: ../../../../../Silmaril/SSA/BaseS7/Commute/Thms.lean
[exchange-defs]: ../../../../../Silmaril/SSA/BaseS7/Commute/Defs.lean
[exchange-proof]: ../../../../../Silmaril/Proofs/SSA/BaseS7/Commute/Obstruction.lean
[exchange]: ../../../../../Silmaril/SSA/MorphismCompleteness/CellExchange.lean
[exchange-test]: ../../../../../tests/ssa/base-s7/Commute.lean
