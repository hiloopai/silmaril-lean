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
when it allows `congNew`. This proof does not establish arbitrary
support-increasing weakening through `replace` or refute it.

`weaken` expresses `on_wk` with the native weakening operations.
`weaken_nameFree` allows all rules when the new variable carries no
names. `fresh₂_not_preserved` isolates the obstruction to the direct
induction. A supported value fresh for the old environment can itself
be the new variable, invalidating the exit's freshness promise.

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
