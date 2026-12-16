# Neel Krishnaswami’s original assertion semantics for λ_lab

**Neel Krishnaswami** wrote *λ_lab with assertions, ideas: types as heap
predicates, and equality relative to a precondition*, in *ssa-v2*,
`notes/lab-assertions-ideas.md` at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note’s SHA-256 is
`be328cd269eadeacdce4275e095c51afe05c7f0c7e4adc0428d42cd8326eecad`.
See the [permission and provenance notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The original semantics, proposed rules, questions and worked regions
are his. The proofs, corrections, abstract presentation and examples
separating rule systems here are new. They leave the pinned development
unchanged. Import [`Silmaril.SSA.AssertionIdeas.Checks`](Checks.lean)
for the complete topic or use the individual headers below.

## Which heaps are compared?

The original equation at `P` tests the heaps **in** `P`. It also requires
both sides to be safe there and to satisfy the exit assertions. This
distinction from the [later powerset calculus](../AssertionPowerset.md)
matters for programs whose result depends on fresh address choice.

Use the existing `AssertionPowerset` interpreter, heap, `Beh`, `raw`,
`Spec.Der` and `Ghost.guard`. Krishnaswami’s `SSA.LTm` retains every
region and label constructor. A refinement is a family of heap predicates
over immutable environments and incoming arguments. The postcondition
is indexed by the exit tag and value. The only observations are a
catastrophic fault or a set of results paired with final heaps. An empty
set has no terminating results. Divergence alongside returns is invisible.

The new names below are relative to `Silmaril.SSA.AssertionIdeas`.

| Note | Public API | Result |
| --- | --- | --- |
| §§1–3 | [`local_iff`, `raw_iInter`](Thms.lean), [`specs_valid`, `run_local`, `typed_sound`](Language/Thms.lean) | Locality as safety monotonicity and outcome inclusion is equivalent to agreement of bare and framed weakest preconditions for **every** postcondition. All λ_lab terms inherit locality from their primitives. Saturating the contracts and erasing them again avoids assuming declared specifications are complete. |
| §§4.1–2 | [`Equation`, `Relative`](Defs.lean), `Equation.seq` | Only reached intermediate exits need to agree. `framed_iff` identifies the later equation with validity of the original one under every assertion frame. `Equation.exact` justifies framing when both sides are strictly local on the precondition. |
| §§4.2, 5.7–8 | [`Relative.simple`, `iUnion`, `subst`, `arrow`, `record`, `op`, `slet`, `ssubst`, `fix`, `step_congr`](Rules/Thms.lean) | Check the original rules on the actual intrinsic syntax. `Spec.Step` selects the reached branch and specializes pure control and value binding. |
| §§4.3, 6.4 | [`equation_iff_guard`, `typing_iff_guard`, `typing_iff_report`, `local_guard_iff`](Guards.lean) | Corrected guard reductions and the exact condition for locality of an assume followed by return. |
| §4.4 | [`Allocation.temporary_eq_any`, `temporary_ne_any`, `choose_exact`](Allocation/Thms.lean) | Allocating, freeing and returning the location agrees with arbitrary choice at the empty heap. A single allocated address separates them, for every exit assertion. |
| §§5.2–3, 5.6, 5.8, 5.11 | [`returnsAs_iff`, `speculate`, `spec_branch`, `spec_stable`, `unswitch`, `hoist_read`, `no_return`, `leak`](Rewrites/Thms.lean) | Characterize discard and value substitution. Hoist an invariant read without naming its value in the context. Prove that a possible return and heap preservation matter. |
| §§5.8–9, 6.4, 7 | [`loop_test`, `simulate`, `fix_inv`, `guard_invariant`](Loops/Thms.lean) | Ordinary inductive invariants characterize loop typing. Relative uniformity needs a safe state map and a commuting square only at the invariant. The map can change the heap, branch or have no results. |
| §5.9 | [`Promotion.promote`](Promotion/Thms.lean) | Replace an allocated cell with a block argument, preserving the original equation even across loops and calls. |
| §§5.5–10 | [`Examples.worked`, `thread_jump`, `count_promoted`](Examples/Thms.lean) | Forward a read through a local call, eliminate an unreachable exit and change its continuation arbitrarily. A loop that increments its private cell returns the initial value plus the iteration count on every heap. |
| §5.10 | [`Worked.correct`](Worked/Thms.lean) | Interpret the [two regions](Worked/Defs.lean) with the original `SSA.Interp.interpL`. The location, zero value and argument of the call are context variables. |
| §§6.4–5, Target A | [`Abstract.targetA`, `term_model`](Abstract/Thms.lean), [`targetA_lab`, `targetA_at`](Embedding/Thms.lean) | Abstract completeness for the indexed calculus over a fixed pure category and assertion oracle. Includes arbitrary primitive equations and a concrete powerset instance. |
| §6.6, Target B | [`Allocation.straight`, `original`, `distinguishes`, `incomplete`, `separates_B_D`](Allocation/Thms.lean) | A counterexample with genuine loop-free heap regions, without an abstract choice instruction. |
| §6.7, Target C | [`Flow.schematic`, `typed_iff`, `not_derivable`, `heap_targetC`](Flow/Thms.lean) | One exact heap test separates schematic validity for freely varying unit actions from derivability by the four fix axioms and the §6.4 guard rules. |
| §6.8, Target D | [`typed_iff_raw`, `targetD`, `heap_complete`](Language/Thms.lean) | Relative completeness with a full predicate oracle and the original unframed extensionality test. |
| §7, direct theory | [`relative_iff_D`, `direct_iff_C`, `Direct.cps`, `direct_complete`](Direct/Thms.lean) | Preserve and reflect typed equations for arbitrary exit records. The stoup is the direct postcondition. A continuation needs to agree only at that postcondition. Relative completeness transfers via dispatch. |

## Corrections and scope

- Equality after guarding the entry omits both typings. Adding either
  typing suffices. Guarding the exits omits safety. `fault_passes_guard`
  shows the problem. `report` observes a final fault as an error exit
  guarded by false. It does not change sequencing to accumulate errors.
- Strict locality is sufficient for equation framing. A restriction on
  the **final** domain alone misses allocation followed by free. Even an
  abstract operation that leaves every returned heap unchanged may filter
  its results according to the frame.
- The proposed §5.6 `spec-stable` premise is insufficient.
  [`flip_local`, `flip_on`, `flip_valid`, `flip_not_stable`](Rewrites/Thms.lean)
  use a local, deterministic call that flips a Boolean cell. The first
  and second calls return unit and preserve ownership of the cell.
  Dropping the second changes the final heap. The corrected rule uses
  [`ReturnsAs`](Rewrites/Defs.lean) on the postcondition of the first
  call. The second must be safe, return at least once and preserve the
  value and the **whole current heap** on every return. This is exactly
  what permits substitution of that return in arbitrary continuations.
- For Target B take natural-number addresses and a pure predecessor.
  Both [regions](Allocation/Defs.lean) allocate and free. One returns
  the address, the other its predecessor. Both ranges at the empty heap
  are all natural numbers. With address 5 occupied only the second can
  return 5, by choosing 6. The equation is underivable even with every
  frame-sound schema and the powerset calculus’s framed Ext rule.
  This negative result concerns that precise algebraic presentation.
  It does not rule out extra unframed rules or a nominal semantics.
- [`Derives`](Language/Defs.lean) includes the algebraic calculus and
  a separate Ext rule. Its premises test the calculated requirements
  for complements of individual result/heap pairs, restricted to the
  original precondition. Primitive specifications must be valid and
  cover every true bare postcondition by a ghost and a local frame.
  The four actual heap rules discharge both hypotheses with infinite
  locations. All predicates, including heap ghosts and greatest loop
  invariants, are available. This is relative completeness, with no
  effective oracle or finitary expressibility claim.

## Eliminating a cell

The two [block interpreters](Promotion/Defs.lean) make non-escape
structural. A block cannot mention the freshly chosen address as a value.
The source allocates once, performs actual reads and writes and frees the
cell on each final exit. The other interpreter substitutes the current
value for reads and passes it to the next block on jumps. The invariant
may relate that value to the visible heap and to the incoming label.
`Checked` requires each external call to be safe and strictly local on
the visible heaps it reaches. Ordinary locality alone suffices for
§5.10 because the same call runs on the same whole heap on both sides.

[`Promotion.exact_extension`](Calls/Thms.lean) lets a client prove
strict locality on an owned footprint and use it on extensions.
`with_temporary` covers two separate calls that allocate and free
another cell and return its address. Their composite is not strictly
local. `local_insufficient` shows why the assumption on each call
matters. A local test for the empty heap blocks in the presence of the
private cell and succeeds after its elimination.

The [promotion proof](../../Proofs/SSA/AssertionIdeas/Promotion/Thms.lean)
does not commute allocations. Each finite computation of the transformed
program visits finitely many finite heaps. Over an infinite address space
the source can pick its private address outside all those domains.
Conversely, every source outcome projects to a transformed one. The proof
uses weakest preconditions of finite approximants, so it also handles
faults and infinitely branching calls. There is no claim about preserving
infinite paths or total correctness. This is a semantic transformation
of block trees with arbitrary back edges, without a syntactic escape
analysis or a compiler from arbitrary `SSA.LTm`.

## Target A and the guard language

Krishnaswami asks for a definition of K1 and completeness for that
class. This is one choice of presentation. Fix a distributive category
of pure maps, a [test algebra and primitive symbols](Abstract/Defs.lean).
The tests are already classes modulo the oracle's equality. Each
context has a Boolean algebra. Substitution preserves its operations.
Existential quantification is left adjoint to weakening and commutes
with substitution. Universal quantification is its Boolean dual.
Equality tests justify substitution in predicates and computations.

The computation model extends Krishnaswami's
[`SSA.IndexedElgotFreyd`](../Krishnaswami/Cat/IndexedFreyd/Thms.lean)
with the action of tests. `Abstract.Der` is an inductive calculus.
Its non-guard rules are the port's (R), (F1–5) and (E1–4) on indexed
combinators. The conditional rules include union, elimination of a
ghost witness, pure uniformity and insertion of an invariant. For
the last rule we require that filtering out back edges outside the
invariant leaves the body unchanged on the invariant. This suffices
even for bodies with faults. The [powerset instance](State/Thms.lean)
proves the law by finite approximation. Take `view := id` to use
exactly the original observations. [`models_posts`](Contracts/Thms.lean)
validates the instruction rule for every valid contract and continuation.

The [term model](../../Proofs/SSA/AssertionIdeas/Abstract/Thms.lean)
quotients computation trees by derivations. In each conditional law,
equality of classes gives a derivation of the premise. Each tree evaluates
to its class. This yields completeness in the universe containing the
trees, with soundness at any size. The [source embedding](Embedding/Defs.lean)
reifies the direct interpreter and uses Krishnaswami's `D` for every
region and label. `eval_direct` and `eval_label` compare the resulting
trees to the original interpreters. `preserves_lab` embeds original
equations and `dispatch` proves the round trip through `C`. Primitive
symbols may expand to guarded trees.

This result varies computations over the fixed oracle. It gives no
syntactic completeness theorem for the pure assertion language itself.
K1 compares untyped denotations. For a typed bare equation also check
one side's safety and postcondition, as in `equation_iff_guard`.

## Target C with exact guards

Consider the [λ_lab region](Flow/Defs.lean) that tests `emp`, executes a
unit action and tests `emp` again. Compare it to running the same region
twice. These terms have no pure symbols. The action is unconstrained.
The test is an entry guard, so a failed test yields no outcomes.

[`wp_cut`](Flow/Thms.lean) gives all observations. From the empty
heap either the action faults, there is no surviving return, or the
only surviving result is unit on that same empty heap. Repeating the
region preserves each possibility. On other heaps the first test
already suppresses the computation. Thus the denotations agree for
**every** interpretation, including nonlocal actions. Safety of the
action on the empty heap is necessary and sufficient for the typed
equation at all heaps. The `emp` test itself is local.

In K1 let the actual state be a heap paired with a Boolean. The tests
see the heap and the action toggles the Boolean. This is a model of
**all** the indexed Freyd, Elgot and guard rules above. It also models
every instruction postcondition rule valid for visible skip, hence
every such rule common to the freely varying safe local actions.
The two final bits differ. Soundness rules out a derivation even with
intermediate terms using data and loops. `separates_A_C` also uses a
nonempty class with the maximal specification of skip.

This answers Target C negatively for the given rules and exact tests
on the original heaps. The proof relies on the ability to isolate a
whole state. It says nothing about completeness with freely interpreted
tests, extra fixed-point or extensionality rules, nominal outcomes or
trace semantics. C3 in the later machine calculus uses different
observations and rules.

## Related results

The [powerset guide](../AssertionPowerset.md) covers the strong Elgot
monad expected in §§1 and 7, the heap equations of §§5.1–5.5 and
commutation with the allocation/free restrictions. The
[completeness guide](../AssertionCompleteness/README.md) gives the
non-enumerability reductions for §§6.2–6.3. The
[flowchart guide](../AssertionFlowcharts/README.md) describes the
separate C3 result for a common framed specification. These judgments
and model classes must be distinguished from the bare equation.

Krishnaswami credits [Calcagno, O’Hearn and Yang (2007)](https://doi.org/10.1109/LICS.2007.30)
for local action and [Cook (1978)](https://doi.org/10.1137/0207005)
for relative completeness. His §6 also discusses Plotkin and Power,
Staton, Luckham, Park and Paterson, Kozen and Smith, Smolka and coauthors,
and Bloom and Ésik. No third-party paper or proof is bundled here.

## Check

With the pinned dependencies, run from the repository root in Bash.

```sh
m=Silmaril.SSA.AssertionIdeas.Checks
lake --wfail build "+$m"
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
