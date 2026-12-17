# Structural rules for Neel Krishnaswami’s λ_lab with assertions

Neel Krishnaswami wrote *ssa-v2*, including “λ_lab with assertions: the theory”
(`notes/lab-assertions-theory.md`), the base judgment and the concurrent proofs.
See the [attribution and source pin](../../../NOTICES/KrishnaswamiSSA/README.md).
This extension supplies new base proofs, adapting his rule induction and
assertion lemmas from `lean/SSA/Conc/Meta*.lean`. It leaves the original
judgments and their soundness theorems unchanged.

Import [`Silmaril.SSA.BaseStructure.Thms`](../../../Silmaril/SSA/BaseStructure/Thms.lean).
Names below are in `SSA.BaseStructure`. Run
`lake build --wfail +Silmaril.SSA.BaseStructure.Thms` and
`lake env leanchecker --fresh Silmaril.SSA.BaseStructure.Thms`.

## Which rules occur in a derivation?

`Rule`, `On` and `Step` are generated from the 123 constructors of
`SSA.Ref.Der` by Krishnaswami’s `Conc.MetaRules`. `On Sg E R j` requires
membership in `R` at every inference. `Step` exposes one inference with a
supplied predicate on its premises. `toOn`, `toDer`, `mono` and `stepOn`
connect these presentations to the pinned judgment. No model soundness or
axiom validity premise is needed for the transformations.

## Sequencing effects (§6.6, S13)

`der_iff_noThen` eliminates both `thenReg` and `thenLab` from all four
judgments. `thenOK` also yields any algebraic suffix on a typing. The
restricted `noThen` adds only region sub-effect and, when equality can change
a typing effect, the rules changing label effects in equations.

`ThenLaws` states the weakening, predicate, order and sequencing laws used
by the proof. Reassociation under a second prefix uses right monotonicity
for parallel composition and the two compound total ghost rules. Unlike the
concurrent rule, base `thenLab` accepts any `Fx`. `Represents` supplies a
preimage at each context when this rule is permitted. We do not deduce
surjectivity or these laws from the weaker soundness interface `Ref.EffAlg`.
`heap_represents` and `heap_then` discharge them for `HeapTypicality.effects`.

## Separating frames (§1.5, S5)

`frameOK` constructs a derivation beside an arbitrary frame without using
`frameReg`, `frameLab`, `frameEq` or `frameEqLab`. This uses only
`FrameLaw`, the frame clause of (F6) for the precondition-indexed order.
`noFrame` specializes to the empty frame and adds no rules. The parallel
threads and the premise with a unique heap in `replace` retain their
original types. In `ax` the two frames combine. In `fixSim` framing commutes
with setting the label effects. `der_iff_noFrame` and
`der_iff_noThen_noFrame` give the unrestricted equivalences.
`heap_frame` proves the order property for the standard heap.

## Value contexts (§§1.3–1.4, S2–S3)

`EffectSubst.map` sends each effect over Γ to one over the target context.
Its laws include identity, composition, binder lifting, invariance of
`fx`, the action generators, sequencing, join, and transport of the
precondition-indexed sub-effect relation. `heapSubst` instantiates the
interface. `subst` acts on the actual terms, assertions, label types
and the region effect. Logical parameters represented by pure values
occurring only in assertions are included.

`der_single` substitutes for the newest variable in **all 123 rules**.
`on_subst` and `der_subst` give simultaneous substitution.
Freshness after substitution implies freshness for the old environment,
which suffices at `new`, `opFresh`, `congNew` and `newInhaleTotal` by
consequence. The total premise of `replace` instead promises freshness
at an exit. `Admissible` therefore requires equality of environment
supports when `replace` is enabled. `admissible_single` and
`admissible_lift` prove this condition for value elimination and its
lifts. The axiom schema absorbs substitution by composition.

`on_wk` adds any variable when the derivation omits `replace`.
The rule set must contain consequence and allow its equational form
when it allows `congNew`.

`weaken` expresses `on_wk` with the native weakening operations.
`weaken_nameFree` allows all rules when the new variable carries no
names. `fresh₂_not_preserved` isolates the obstruction to the direct
induction. A supported value fresh for the old environment can itself
be the new variable, invalidating the exit's freshness promise.

### Counterexample to general weakening (§1.3)

Import [`Silmaril.SSA.BaseStructure.Weakening.Thms`](../../../Silmaril/SSA/BaseStructure/Weakening/Thms.lean).
This new counterexample refutes S2 for all four forms of the pinned
judgment with general valid specifications. It uses Krishnaswami’s
standard machine, `HeapTypicality.effects` and the empty region axiom
set. Only the allocation postcondition changes. The allocated cell
may contain the argument or any pointer. Its address is still fresh.
`Weakening.specs_valid` proves validity of all five contracts.

The closed program generates a name, allocates a cell containing its
pointer, reads the cell, frees it and returns the value. The contract
guarantees a pointer, hence a name fresh for the empty environment.
For each name the required value and empty output heap are unique.
`Weakening.closed_equation` uses `replace` to equate this program,
with a forwarding label, to the one-name specification statement.

Add one unused location variable. `Weakening.open_equation_valid`
proves semantic validity by Krishnaswami’s substitution theorem.
`Weakening.open_equation_underivable` excludes **every** derivation
of that same equation. The key is `Weakening.redirect_der`. In
any derivation, replace each sequential allocation argument by the
pointer to the added variable. This preserves the precondition and
strengthens the imprecise postcondition. The induction leaves the
two threads of a parallel composition intact. It covers all 123
rules, including `replace` and the equality-based effect changes.

The specification statement is unchanged. With the standard
allocation contract, `Weakening.exact_left` shows that the modified
program now returns the added name. `Weakening.separates` proves it
cannot agree on the empty heap with the weakening of **any** closed
region of this result type. The added name is in the support of an
outcome. A closed region on the empty heap has no free names in
any outcome. Soundness would require agreement.

`Weakening.replace_needed` applies positive weakening to rule out
any proof of the closed equation omitting `replace`.

#### Typings can lose determinism

Let the scheduler choose between the code above and a direct return
of a newly generated pointer. Both branches meet the closed
one-name postcondition. The choice is total and nonblocking, so
`replace` equates it to the same specification. Transitivity and
`eqEffectReg` give the choice the deterministic effect of the
first implementation.

After redirection, the first branch returns the added name and the
second still returns a private name. Both branches have an exit.
The scheduler can step to either branch without binding any names.
Determinism of the choice would force agreement of the branches
in every frame, contradicting `separates`. Abstraction over a unit
argument gives the two label examples.

| Judgment | Derivable in the empty context | Excluded after adding a location |
| --- | --- | --- |
| Region equation | `closed_equation` | `open_equation_underivable` |
| Label equation | `closed_label_equation` | `open_label_equation_underivable` |
| Region typing | `region_total` | `no_region_det` |
| Label typing | `label_total` | `no_label_det` |

These names are in `SSA.BaseStructure.Weakening`. The two typing
conclusions exclude every effect promising determinism in either
mode. `label_replace_needed` shows that even the closed total label
has no proof at its stated effect omitting `replace`.

For any `EffectSubst`, `valid_subst` and `valid_wk` transport
**semantic validity** of all four judgments without requiring
equality of supports. Apply them to `sound` of a closed derivation
to recover validity of the original weakened judgment. The
nondeterministic behavior above concerns the modified program.

An [inline producer](../ssa-v2/comparisons/inline-independence.md)
refutes all four forms even for the unchanged `Std.specs`. For positive results see
[weakening through allocation](#weakening-through-allocation-13-s2) below. The typing
examples do not rule out weakening with a loss of effect information.
For the standard effect table, the next results cover inserted typings
that use `replace` and omit `roInv`.

Build with `lake build --wfail +Silmaril.SSA.BaseStructure.Weakening.Thms`
and replay with `lake env leanchecker --fresh Silmaril.SSA.BaseStructure.Weakening.Thms`.

## Substitution for the stoup (§1.6, S4)

`Scoped Sg E True` forbids `roInv` on the active stoup. The body of
a stoup binding, the recursive body of either fix rule, the threads
of a parallel composition and the equations in the effect rules
remain ordinary `Ref.Der` premises. `scoped_der` recovers the base
derivation and `on_scoped` admits globally restricted ones.
`scopedThen` removes both sequencing rules locally.

`ssubst_reg` and `ssubst_lab` substitute in either mode. The result
can be total when both premises are total. The region effect already
includes its exits, so it is unchanged (§6.6). `stoupOK` gives the
framed version after sequencing elimination. In partial mode the
compound total rules decompose into their individual ghost operations.
`ssubst_eqReg` and `ssubst_eqLab` use both equations and all four
typings. They pass through stoup-let congruence and two stoup β steps.

The inserted label's typing must omit `replace` to move under arbitrary
binders. `typing_noReplace` discharges this restriction for typings
without equality-based effect changes. The inserted label may use
`roInv`.

### Why the local restriction matters

Import [`Silmaril.SSA.BaseStructure.Read.Thms`](../../../Silmaril/SSA/BaseStructure/Read/Thms.lean)
for the base counterexample, adapted from Silmaril’s
[concurrent StoupRead proof](../../../Silmaril/SSA/StoupRead/README.md).
It uses the same unit observation `someZero`, Krishnaswami’s unchanged
`Std.specs` (including the empty region axiom set) and
`HeapTypicality.effects`. The terms here are `Ref.RTm`.

The receiving region reads the owned zero cell, observes a zero cell at
an unspecified address, and jumps. Read-only invariance lets the jump
require the original cell. The inserted label reads that address again.
Both have total typings and the inserted derivation omits `replace`.

`Read.necessary` proves a necessary condition on heap domains by
induction over the full `Ref.Der`, including both sides of each
equation. With a singleton input the observation consumes the entire
domain in the typing rule. Its continuation must work for a singleton
at **every** address. A read at one fixed address fails this test.

`Read.region_failure` and `Read.label_failure` rule out both modes,
all effects and equations with the substituted left side at the
stated assertions. `Read.active_invariant_needed` uses the positive
S4 theorem to exclude any alternative derivation avoiding `roInv`
on the active stoup. This is syntactic nonderivability. It makes no
claim of a runtime fault or of failure for every read-only program.

Build with `lake build --wfail +Silmaril.SSA.BaseStructure.Read.Thms`.
The companion imports the structural header, so fresh kernel replay
on this target also checks the positive results.

## Generation (§1.7, S6)

`Regular` excludes exactly `roInv`, `eqEffectReg` and `eqEffectLab`.
`regular_iff_gen` characterizes its derivations. `generation` also
accepts smaller rule sets containing the structural block. The proof
eliminates frame and sequencing, then collects consequence, narrowing,
mode change and sub-effect at the leaves. `OrderLaws` gives reflexivity,
transitivity, restriction to stronger preconditions and the least effect.

`GenReg` is a finite tree of disjunctions, existential quantifiers and
bottom. Its leaves give an actual nonstructural `Step` with derivable
premises, the mode and stoup comparisons, the precondition entailment
and the effect bound. `GenLab` uses intersection and existential
closure. An equation in `Gen` only exposes its final inference.
`op_inv` recovers the ghost, frame and continuation effect, including
the additional freshness hypothesis allowed by `opFresh`.
`op_generation` flattens the tree into a finite list of `OpInstance`
witnesses. Every state satisfying the input precondition satisfies
one list member. Each member closes a plain or fresh action contract
under zero or more existential binders and types the continuation at
the correspondingly weakened original stoup, in the original mode.
`fix_inv` separates the partial and well-founded total premises.

## Root β rules (§1.8, S7)

`Structural` collects the preceding hypotheses and the two join
inclusions. `heap_structural` and `heap_arrowBounds` prove the
assumptions for the pinned heap table. Starting from a `Regular` typing,
the following give ordinary `Ref.Der` typings and equations.

| Rule | Preservation | Equation from the left typing alone |
| --- | --- | --- |
| let, product, both injections, region stoup-let | `reg_beta` keeps the effect | `reg_beta_eq` |
| pair projections, label stoup-let, fix unfolding in either mode | `lab_beta` keeps the label type | `lab_beta_eq` |
| jump to a lambda | `arr_beta` retains all requested predicates | `arr_beta_eq` |

The jump compares meanings, so `arr_beta_exact` also asks that the
comparison imply sub-effect at the current precondition. `ArrowBounds`
supplies conjunction at a join and a weakened upper bound preserving
predicates when hiding a variable. The heap table compares meanings
directly. The theorems concern root contractions. Contextual rewriting and
the other equality schemas mentioned in §8.3 are outside their scope.

### New result for total fix

Section 1.8 leaves total fix-β open and suggests requiring a transitive
variant order. `fix_beta_total` establishes totality of one unfolding
for the pinned judgment under the same `Regular` restriction and
`Structural` hypotheses. It adds no order premise.

At a total introduction with variant-indexed type M, the already
typed loop has type ∃n. M. Krishnaswami’s `SubD.ex_wk_lower` lets
this type serve at the more restricted recursive entry. Narrowing
and existential closure give the body type ∃n. M under that same
recursive type. Substitute the pair of the input label and the
original total loop using S4. Intersections, subtyping and outer
existentials follow by induction on `GenLab`. Well-foundedness
and equivariance still come from the original total introduction.

## Exact effects with replacement (§§1.6 and 1.8, S4 and S7)

Import [`Silmaril.SSA.BaseStructure.Standard.Thms`](../../../Silmaril/SSA/BaseStructure/Standard/Thms.lean).
The following are new proofs in `SSA.BaseStructure.Standard`. They use
Krishnaswami’s standard model and `HeapTypicality.effects`. They quantify
over the action contracts and region axioms, so in particular apply to
the original `Std.specs` with its exact allocation postcondition.

`NoInv` permits 122 base rules, including `replace`, `eqEffectReg`
and `eqEffectLab`. It excludes only `roInv`.

* `ssubst_reg` and `ssubst_lab` take a `NoInv` typing for the inserted
  label and a `Scoped … True` typing for the receiver. Only the latter’s
  active stoup is restricted. The result retains the exact effect or
  label type. Both premises can be total. `ssubst_eqReg` and
  `ssubst_eqLab` also take the two unrestricted equations.
* `reg_beta`, `arr_beta` and `lab_beta` take just a `NoInv` typing of
  the redex. Each returns **both** the typing at the original mode and
  effect and the equation, in ordinary `Ref.Der`. These cover the same
  root contractions as the table above, including total fix unfolding.

The proof avoids weakening an equation about a fresh allocation.
`erase_reg` and `erase_lab` take a typing to `Regular` by forgetting all
three effect guarantees in the exits and conclusion. In a change of
effect by equality, the first typing premise suffices. The regular
typing can now move under binders. In S4 the receiver also gets a
suffix `Fx.none`. The stoup-let with its original effects is equal by β
to the substitution at the looser effects. Symmetry and the two
effect-change rules restore the guarantees. Label equations explicitly
identify types after setting all effects to `Fx.none`. In S7 the original
redex supplies the stronger typing directly.

This argument does not move the original effect proof under a binder
or prove unrestricted S2. An inserted typing needing both replacement
and read-only invariance is outside the two S4 results.

### Standard allocation contract and total substitution

```lean
import Silmaril.SSA.BaseStructure.Standard.Thms

open SSA SSA.Ref SSA.BaseStructure

example {Γ : Ctx SSA.Std.sig} {l k : SSA.Std.sig.LTy} {L : LTyR (SSA.Std.model ℕ) Γ l}
    {M : LTyR (SSA.Std.model ℕ) Γ k} {t : RTm (SSA.Std.model ℕ) Γ l (.lab k)}
    {r : RTm (SSA.Std.model ℕ) Γ k .reg} {P : Assn (SSA.Std.model ℕ) Γ} {ε : Fx}
    (hr : On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Standard.NoInv (.reg .tot M r P ε))
    (ht : On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Standard.NoInv (.lab .tot L t M)) :
    Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) (.reg .tot L (r.ssubst t) P ε) :=
  Standard.ssubst_reg (on_scoped (fun h => h rfl) hr) (Mode.Below.refl _) ht
```

Build with `lake build --wfail +Silmaril.SSA.BaseStructure.Standard.Thms`
and replay with `lake env leanchecker --fresh Silmaril.SSA.BaseStructure.Standard.Thms`.

## Weakening through allocation (§1.3, S2)

The same `Standard.Thms` header proves a new positive result for
**unchanged** `Std.specs`, including the original allocation contract,
and `HeapTypicality.effects`. It allows all four judgments, exact
effects, both modes, arbitrary added sorts and simultaneous value
substitution with no restriction on environment support.

The restriction is local to `replace`. Its first premise types a
producer that returns to a single exit. `Producer.block` takes its
ordinary total, nonblocking certificate and evidence that the code
is a [deterministic heap block](../../../Silmaril/SSA/HeapTypicality/Blocks/Defs.lean).
The code can branch, bind values, read, write, free and allocate
arbitrarily many times. There is no one-allocation bound.
The block certificate can use **all 123 rules**, including further
replacements. The next section gives two more ways to certify producers
with loops and scheduler choice.

`WithProducers.replace` takes that certificate and the original
uniqueness premises and two endpoint typings. `step` admits all
other base inferences without restriction on their code, including
read-only invariance, both equality-based effect changes, loops and
ghost commands. `of_noReplace` embeds the earlier fragment.
`producer_der`, `producer_wk` and `producer_subst` conclude in the
original base judgment with its empty set of region axioms.

### Why the old exit can be strengthened

`freshExit Q` is the assertion ∃y. Q(y, result) ∧ y fresh for Γ.
Substituting into this assertion preserves its reference to the
**old** environment. Replacement in the new context needs freshness
for the **new** environment.

* `freshExit_move` adapts the witness swap in Krishnaswami’s
  `lean/SSA/Ref/Replace.lean`. If the witness collides with a newly
  visible name absent from the result and returned heap, exchange it
  with a name outside all their supports. Equivariance preserves Q.
* `fresh_post` justifies this step on every unframed run with bound
  names chosen away from the new environment. The unique initial heap
  is supported by the old environment. The final value and heap use
  only these names and the names bound by the run. This semantic lemma
  accepts **arbitrary** producer syntax and even partial typings.
* `block_producer` applies `HeapTypicality.block_total` to recover a
  total deterministic, nonblocking typing at the new fresh exit.
  The block proof reconstructs allocation as a real step with a
  bound name. A criterion requiring the bound set to be empty would
  exclude allocation.

To reuse the base substitution induction, the proof temporarily
collects region equations with a standard derivation for **every**
substitution. Each replacement contributes one such equation. Each
use of this auxiliary schema is eliminated by the supplied derivation
and framing. No equation oracle or validity premise is added to the
public theorems.

### Allocating a live cell

`allocate_producer` and `allocation_equation` take any pure argument.
Their certificate identifies both the returned address and the
contents of its singleton heap. This example extends the closed
equation by a location variable.

```lean
import Silmaril.SSA.BaseStructure.Standard.Thms

open SSA SSA.Ref SSA.BaseStructure

example : Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
    (wk (.base SSA.Std.SBase.loc) (Standard.allocationEquation (Γ := []) (.pop (SSA.Std.SPOp.num 0) .unit))) :=
  Standard.producer_wk (Standard.allocation_equation _) _
```

### Loops and scheduler choice

Two further certificates extend `producer_wk` and `producer_subst`.
The restriction applies at the first premise of each `replace`. It
imposes no additional condition on its continuation.

| Certificate | Conditions on the producer |
| --- | --- |
| `Producer.heap` | Total and nonblocking via `HeapRule`. May use read-only invariance, total fix, all five actions, `new` and `exhale`. |
| `code_producer` | `HeapCode` and a total `NoInv` typing. Both equality-based effect changes and replacement are allowed. No nonblocking premise. |

`HeapRule` excludes exactly `inhale`, `inhaleTotal`, `refillTotal`,
`newInhaleTotal`, `observe`, `par`, `eqEffectReg` and `eqEffectLab`.
`HeapCode` excludes inhale, observation and parallel composition in
the producer itself. Equation intermediates can contain these commands.
Neither certificate requires a bound on allocations or deterministic
control flow.

`heap_producer` transforms the actual typing, preserving the mode
and all effect guarantees. For each target environment δ, protect the
names in its support that are absent from the source environment σ(δ).
Require the source environment, owned heap and values passed to exits
to avoid those names. The set stays fixed when moving under binders.
The standard postconditions preserve avoidance. For allocation, use
`opFresh` even when the original proof used `op`. The stored value
is the argument, so its names come from the source environment.
At existential and recursive premises a permutation moves the ghost
witness away from the protected names and fixes the data, including
the current variant. Equivariance preserves the strict comparison.
At the root, exactness discharges avoidance for the input heap.
`freshExit_move` gives the required postcondition.

`code_producer` assigns `Fx.nbOnly` to every exit and region.
Each of the allowed primitives is nonblocking. As in S7, only the
first typing at each equality-based change is needed. This yields a
`Producer.heap` certificate. `producer_exit` handles either
constructor and returns the total nonblocking typing needed to
instantiate `replace`.

### The same programs under the two allocation contracts

`stored_equation` and `stored_typing` use the exact programs from
the earlier counterexamples. With `Std.specs`, the pointer supplied
to allocation serves as the read ghost. Replacement and effect
change recover determinism of the scheduler choice.
`stored_weakened` proves **all four** judgments after adding a
variable of any sort, including a location.

```lean
import Silmaril.SSA.BaseStructure.Standard.Thms

open SSA SSA.Ref SSA.BaseStructure

example :
    let j := wk (.base SSA.Std.SBase.loc) (Weakening.regionTyping ℕ .tot Fx.detNb)
    Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) j ∧
    ¬ Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ) j :=
  ⟨(Standard.stored_weakened ℕ _).2.2.1, Weakening.no_region_det ℕ .tot .detNb trivial⟩
```

The block argument and the two certificates give sufficient conditions.
An arbitrary producer may use ghost
observation, or may need both read-only invariance and equality to
change effects. The action and heap specifications in these positive
theorems are Krishnaswami’s original ones.

### Weakening can require a different final rule

With a `HeapCode` producer, `heap_last_replace` keeps `replace` as
the final inference when adding a variable of any sort. Each of
the three typings need only omit `roInv`. Arbitrary nested
replacements are allowed. The producer can recover nonblocking
by `code_producer`. The endpoint effects are immaterial to the
equation, so `loose_reg` forgets their guarantees while retaining
the original stoup. `last_subst` uses either kind of producer
certificate and permits simultaneous substitution.

Here is a limit on that argument with **unchanged** `Std.specs`. `ghostProducer`
inhales a location with the empty heap, allocates a temporary cell
containing that pointer, frees the cell and returns the location.
`returnedName` identifies the return value with the witness and
requires the empty heap.

`ghost_closed` types the closed producer at the fresh exit with
totality, determinism and nonblocking. It uses neither `replace` nor
`roInv`. The empty environment has no names. Krishnaswami’s
`newInhale` equation transfers the effect of explicit name generation
to the inhale. `ghost_last_replace` proves that the resulting
`ghostEquation` can end in the original replacement rule.
`ghost_last_noInv` proves that every premise can omit `roInv`.

Now add an unused location variable. `ghost_no_fresh` excludes every
typing of the weakened producer at the **new** fresh exit, in either
mode and at any effect. The proof uses a necessary condition derived
by induction over all 123 rules. The inhale rule must accept every
ghost value allowed by its assertion. Choose the added location.
The continuation can return it on any input heap, leaving the heap
unchanged and choosing its allocation away from any finite set. This
follows by soundness and renaming an exiting run of the continuation.
The condition survives framing and read-only invariance because the
heap is unchanged. The returned value forces the only possible
witness to be the added location, which is already in the environment.

Consequently `ghost_not_producer` excludes the certificates above for
this producer. `ghost_no_last_replace` also rules out **every**
replacement instance with the weakened equation as its conclusion.
The two program terms determine the producer and both assertions.
The unused unit argument in the statement can be filled to recover
the original assertions from their renamings.

The equation itself **does weaken**. `ghost_equation` first replaces
the explicit name generator and then uses the equivalence with inhale
and stoup-let congruence. The example refutes a rule-by-rule proof
of S2 that preserves the final replacement inference. A separate
[interpretation](../ssa-v2/comparisons/inline-independence.md) rules out
every derivation of the shifted equation for the inline isolated-cell producer.

```lean
import Silmaril.SSA.BaseStructure.Standard.Thms

open SSA SSA.Ref SSA.BaseStructure

example :
    let S := SSA.Std.specs ℕ
    let E := HeapTypicality.effects ℕ
    let j := Standard.ghostEquation ℕ
    let j' := wk (.base SSA.Std.SBase.loc) j
    Step S E (Der S E) .replace j ∧
    ¬ Step S E (Der S E) .replace j' ∧ Der S E j' :=
  ⟨Standard.ghost_last_replace ℕ, Standard.ghost_no_last_replace ℕ,
    Standard.producer_wk (Standard.ghost_equation ℕ) _⟩
```
