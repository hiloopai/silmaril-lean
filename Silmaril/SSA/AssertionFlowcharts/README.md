# Flowchart completeness in Neel Krishnaswami’s SSA calculus

**Neel Krishnaswami** wrote *ssa-v2*, the machine semantics and proof
rules used here, and posed C3 in `notes/lab-assertions.md` §6.4.
See also `notes/lab-assertions-ideas.md` §§6.2 and 6.7 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [pinned port](../../../docs/ssa/guides/ssa-krishnaswami.md).
The results below are **new Silmaril proofs**. The original calculus is unchanged.

## Which version of C3?

C3 asks whether the control and fix rules suffice for equations of
unit-action flowcharts valid under all interpretations of the actions.
[Language.C3At](../AssertionCompleteness/Targets/Defs.lean) specifies
the model class, common assertions, inputs and exits.
Validity means the pinned `SSA.Ref.EqReg`. Both sides must be safe
and have the same machine outcomes in every frame. Divergence counts
as an outcome. The machine does not report an action trace.

[ControlEq](../AssertionCompleteness/Targets/Rules.lean) selects structural
and congruence rules, value rewrite, beta/eta and **all five** fix rules
from `SSA.Ref.Der`. Equational premises also need this certificate.
Typing premises may use the full calculus. The certificate concerns
existence of a proof by those rules, independently of the identity of a
proof in `Prop`.

**The control rules are incomplete even when the actions and tests
vary.** The obstruction is the machine's treatment of infinite runs.
For everywhere-enabled actions the input assertion can be true.
For partial actions there is a counterexample with a common assertion
about the action's transitions. The exact difference matters.

There is a second counterexample for a fixed framed specification.
For **all partial interpretations and trivial assertions**, C3
holds with the library's observation effects or any effects satisfying
the [pure identity laws](Nested/Defs.lean). The
[nested completeness theorem](Nested/README.md) covers any pure
control graph, including divergence.

## Varying actions and tests

Import [ActiveLoop.Thms](ActiveLoop/Thms.lean) and open
`Silmaril.SSA.AssertionFlowcharts.ActiveLoop`. Both
[programs](ActiveLoop/Defs.lean) have empty input, a unit exit, a
pure test of type `1 → 1 + 1` and no data variables. On the left
result they exit. On the right, `tested active` runs `tick()` forever
and `tested silent` repeatedly jumps to the same label. The extra
scheduler symbol occurs in neither term. Each interpretation fixes
the test result, which can be either tag. More generally, `branch_eq`
allows any pure test on the input. Only the right arm needs the
progress condition. In the separating model, `branch_control_iff`
proves the original control equation derivable exactly when every
admitted input selects the left arm.

| Class of interpretations | Input assertion | Framed validity | Failure of C3 |
| --- | --- | --- | --- |
| Every `Ref.Model` where `tick` has a nonempty step at every state | True | `enabled_valid` | `not_C3At`, `not_C3` |
| Every `Ref.Model` of this signature, including partial actions | `ready` | `partial_valid` | `partial_not_C3At`, `partial_not_C3` |

For the first row, `tested_iff` proves the exact criterion at a
single interpretation. The test must select the exit, or the action
must be enabled everywhere. No determinism or state preservation is
required. If the test selects the loop, a single fault or empty step
set defeats the equation under the trivial precondition.
`enabled_of_spec` also covers models validating the unrestricted
framed instruction contract.

For the second row, `ready` requires every framed starting state to
lie in a set on which the action is enabled and which is closed under
all outcomes. Quantifying over renamings makes this assertion
equivariant even when the machine is not. The predicate refers only
to individual steps. It can exclude inputs, and holds everywhere in
the separating model. `loop_eq` gives a sound replacement of the
action loop by silent divergence under this condition, for any exit
contract. The criterion follows from the pinned safety and divergence
definitions (§5.1).

### Why no control proof exists

* The [separating model](ActiveLoop/Model.lean) uses a bit with XOR
  as the separation operation. `tick_step` flips the bit,
  `Cell.flip_ne` and `tick_not_readOnly` check that the action really
  changes state. Locations are natural-number names with identity
  interpretation. Both instructions satisfy `Machine.LocalAct`.
  Equivariance, no invention of names, W1, W2 and validity of the
  framed specifications are proved. There are no region axioms.
* `typings` gives both programs ordinary partial typings with
  deterministic, nonblocking effects. `not_control` excludes a
  `ControlEq` proof for **every** effect algebra, satisfiable
  precondition and exit contract in this model. It allows arbitrary
  intermediate terms and model-specific typing premises.
* The proof [selects actual machine steps](../../Proofs/SSA/AssertionFlowcharts/ActiveLoop/Select.lean).
  A growing natural number tracks the bit in its parity and reserves
  names below it. The [invariant](../../Proofs/SSA/AssertionFlowcharts/ActiveLoop/Invariant.lean)
  tracks finite exits and whether the selected path reaches the
  bottom tree after finitely many nodes. Only the silent loop does.
  This observation is used to separate proofs. The pinned machine's
  outcomes include divergence for both loops.
* For [arbitrary fix simulations](../../Proofs/SSA/AssertionFlowcharts/ActiveLoop/Simulation.lean),
  each bounded set of names allows only finitely many values of a
  given type in this model. The selected path through a total
  mediator therefore has bounded final clock on bounded inputs.
  Round matching preserves whether the clocks stay bounded.
  [Fresh renaming](../../Proofs/SSA/AssertionFlowcharts/ActiveLoop/Typed.lean)
  handles existential witnesses and the variants in `fixUnique`.

This refutes the indicated versions of C3 for the sequential
outcome semantics. It does not refute completeness with a trivial
precondition over *all* partial interpretations, or decide
completeness for a fixed standard heap, trace semantics or the full
derivation system. The state bit is a cancellative group resource.
The proof uses that any owned bit can be framed to either physical
bit. See the [checked examples](ActiveLoop/Checks.lean).

## A typing rule for nonreturning regions

Import [Divergence.Thms](Divergence/Thms.lean) and open
`Silmaril.SSA.AssertionFlowcharts.Divergence`.
The new rule equates two regions when each has a **nonblocking
partial typing with an impossible postcondition at every label**.
It is sound for sequential outcomes, including state-changing
instructions, arbitrary nested fixes and multiple exits.

[Nonreturning](Divergence/Defs.lean) requires an ordinary `Ref.Der`
typing. The port's predicate `nb` means there is at least one outcome
in every frame, with a support condition on exits. It does not mean
that every possible run avoids blocking. With all exits forbidden,
the only outcome left is divergence. `valid_iff` characterizes
exactly this behavior at the level of **semantic** typings.
`Only.typed` also explains why a whole diverging region can
satisfy the sequential read-only predicate even when its individual
steps modify the state. No such replacement is justified here for
observers of intermediate states or concurrent executions.

| Declaration | Conclusion |
| --- | --- |
| `Nonreturning.only`, `Only.eq_iff` | Derivable nonreturning typing implies the divergence-only behavior. Equivalence to such a region is exactly that behavior. |
| `Certificate.nonreturning`, `Certificate.sound` | Two independent typings yield a sound equation. A certificate can also use a control-and-discard proof on another part of the input. |
| `complete` | For regions with independent `Split` typings, certificates are equivalent to framed validity with one unrestricted exit. |
| [`tested_certificate`, `branch_certificate`](Divergence/Branch.lean) | Construct certificates directly for the counterexample, even when a pure input-dependent test chooses the branch. |

For `complete`, each region must cover the input by two assertions.
On one it has a total read-only typing specifying a pure result.
On the other it has a nonreturning typing. The identity effect
must carry all three guarantees. The [proof](../../Proofs/SSA/AssertionFlowcharts/Divergence/Complete.lean)
uses agreement at the empty frame to rule out unlike cases. On the
common returning part it applies the discard repair below. On the
common diverging part it uses the two typings. The theorem assumes
neither that the covers are the same nor that the result expressions
are equal.

This is a separate certificate checked against the original
semantics. The new divergence rule is **outside** `ControlEq`
and is not claimed derivable by `Der`. No rule or axiom is added
to the pinned calculus. Establishing the needed typings is a real
restriction on completeness. This repair does not cover arbitrary
returning effects, programs that can both return and diverge on
the same input, or unconditional blocking. See the
[examples](Divergence/Checks.lean) and the port of
`lean/SSA/Run/{Behave,Div,Holds}.lean`.

## All partial interpretations with trivial assertions

In this reading of C3 the two programs must be safe unconditionally
even if *every* unit action faults. This case admits an exact
reduction, for arbitrary signatures, nested fixes and record labels.
Import [Partial.Thms](Partial/Thms.lean) and open
`Silmaril.SSA.AssertionFlowcharts.Partial`.

* `faulting I` keeps all values, tests, states and scheduler choices
  of `I`. Only the scheduler's instruction kind keeps its steps.
  Its two distinct responses rule out a unit result.
  `tree_eq` proves that changing these steps leaves the denotation
  of real syntax unchanged, even through fixes. `forced` uses
  framed safety to exclude every action node on admitted inputs.
* `valid_iff` characterizes universal validity with unrestricted
  assertions. At **every** interpretation and input the two trees
  are identical, and either return silently or equal bottom.
  This uses the obligation to prove safety on both sides of
  `EqReg`. Simply comparing outcomes could identify two faults.
* [`cut`](Partial/Defs.lean) replaces each action and its
  continuation by a silent back edge. `cut_pure` proves syntactic
  absence of actions. `cut_eq` proves equality of trees on silent
  inputs. `cut_control` derives this rewrite by the C3 rules in
  **any** model for a semantically typed region silent on its
  precondition. It works for arbitrary instruction arities.
* `C3At_iff_pure` and `C3_iff_pure` reduce the completeness
  question with all partial interpretations and trivial assertions
  to the same question for syntactically pure regions. The choice
  of effect algebra in the reduction is arbitrary.
* [`Nested.pureC3At`, `Nested.C3` and `Nested.observation_C3`](Nested/README.md)
  solve the pure problem and thus establish this version of C3.
  The derivation uses three laws of the identity effect. The
  library's observation effects satisfy them at every model.
  In a fixed model `Nested.complete` and `Nested.complete_lab` allow
  arbitrary input assertions and unrestricted exits.

The [proof of the rewrite](../../Proofs/SSA/AssertionFlowcharts/Partial/Cut.lean)
uses the weakest precondition for silent execution with the specified
exit contract. At a fix, one unfolding gives both the invariant of
the back edge and the contract of the continuation. At an action
the input assertion is inconsistent. The proof uses `botEq` there
and congruence at the enclosing terms. No discard or instruction
equations are needed. The [examples](Partial/Checks.lean) include a
dead changing loop and exclude erasure of a reachable one.

## Completeness for pure transitions

[PureLoop.run](PureLoop/Defs.lean) takes an initial argument of type
`A` and a pure expression `v` of type `B + A` in the environment
extended by that argument. In each round a left result exits with its
payload. A right result jumps back with the next argument. The program
is a real `LTm` using `fix`, a block, a test and two jumps. A sum
type can represent multiple control locations, each with its own data.
There is no size bound on the types, the expression or the run.

Import [PureLoop.Thms](PureLoop/Thms.lean) and open
`Silmaril.SSA.AssertionFlowcharts.PureLoop`.

| Declaration | Conclusion |
| --- | --- |
| `den_ret`, `den_bot` | A finite path `Ends` gives a return. Absence of any such path gives the bottom tree. |
| `valid_iff` | On admitted inputs the two loops have the same partial result function, and every returned value satisfies the postcondition with the original owned state. These conditions exactly characterize framed validity. |
| `complete`, `control_iff` | Validity yields a pinned derivation with a `ControlEq` certificate. With the port’s soundness hypotheses, the converse also holds. |
| `schematic` | Validity over any model class gives the C3 conclusion at a chosen member, with region axioms disabled. |
| `subdivide_control` | Adding one silent transition per round preserves the equation with any valid exit contract. |

The loops can have different state types and iteration counts. The
input assertion, single exit postcondition and exit effect are
arbitrary. The derivation uses `PureJoin`, which says the join of
two identity effects has all three predicates. The
[example](PureLoop/Checks.lean) checks this law, subdivides a tag test
and requires that any exit return the original input. One input exits
and the other diverges.

### How the proof handles nontermination

1. [Paths](../../Proofs/SSA/AssertionFlowcharts/PureLoop/Paths.lean)
   reflects equality of outcomes in the empty frame back to agreement
   on finite exits. The same frame recovers the postcondition.
2. On terminating inputs, bind the common result in the assertion.
   [Variant](../../Proofs/SSA/AssertionFlowcharts/PureLoop/Variant.lean)
   packs the environment and current argument into one ghost value.
   The next-state relation restricted to terminating paths is
   equivariant and well founded. [Unique](../../Proofs/SSA/AssertionFlowcharts/PureLoop/Unique.lean)
   uses `fixUnique` to equate each loop to the jump returning the
   bound value.
3. On the complement, [Simulation](../../Proofs/SSA/AssertionFlowcharts/PureLoop/Simulation.lean)
   derives the one-round simulation equation. The exit arm is
   unreachable and the invariant holds on the back edge. The total,
   deterministic map to unit lets `fixSim` collapse either loop to
   `forever`. Existential elimination and disjunction join the cases.

This is relative completeness. The assertion language of the port
allows semantic predicates, including existence of a finite exit path.
There is no termination decision procedure or computable proof search
here. The result concerns the given transition syntax. A reduction of
arbitrary nested fixes or record labels to that syntax is unnecessary
for [completeness at unrestricted exits](Nested/README.md). The
single-transition theorem allows arbitrary exit assertions. The
transition cannot inspect or modify the machine state.

## Why the rules cannot erase a framed action

[UnitAction](UnitAction/Defs.lean) compares `tick(); exit()` and
`exit()`, with empty inputs and unrestricted assertions. The only
action used has type unit to unit and the specification
`{emp} tick() {emp}`. The additional scheduler symbol required by
`Ref.Model` occurs in neither program. `World` ranges over all models
meeting the port’s soundness hypotheses for these specifications.
It contains [heaps](UnitAction/Model.lean), with the standard heap,
name space and scheduler behavior. There are no region axioms.

* `World.tick_step` derives the singleton, state-preserving step
  from `Ref.Spec.Valid`. Take empty ownership and the entire state as
  frame. Any private names outside the support disappear under the
  port’s `Nom.Res` equality.
* [control_preserves_return](Thms.lean) holds in **any** model meeting
  the hypotheses of `Ref.Der.sound`. On admissible inputs the two
  trees agree on every return before the first action node.
  [Iteration](../../Proofs/SSA/AssertionFlowcharts/Iteration.lean)
  reduces this observation of least iteration to a finite path.
  [RulesFix](../../Proofs/SSA/AssertionFlowcharts/RulesFix.lean)
  uses the variant in `fixUnique` and matches paths through an arbitrary
  mediator in `fixSim`. Typed silent edges preserve the owned state.
  The proof permits arbitrary intermediate terms.
* [tick_valid, tick_not_control, not_C3At and not_C3](UnitAction/Thms.lean)
  combine these facts. Only the direct exit returns silently. No choice
  of effect algebra gives a control proof, even in a single member of
  the class. With the example’s effects both programs have total typings.

## A repair using an existing rule

Add the pinned `Der.discard` of §4.10. [WithDiscard](Defs.lean) allows
chains of control equations and discard instances. In particular every
`Repaired` equation has a `Ref.Der` witness.

[normalize and complete](Thms.lean) apply to arbitrary control graphs
with one exit. Each region needs a **total, read-only typing** whose
postcondition implies that the returned value equals a given pure
expression. For unit, `returns_unit` removes the value condition.
The identity effect must carry all three predicates.
The proof rewires the exit to return the pure expression, discards
the region, and uses conditional value rewrite on the resulting jumps.
For the unrestricted exit contract, derivability by these chains is
equivalent to framed validity. `tick_discard` supplies the concrete
derivation missing from C3. This repair needs no new rule of inference
or hypothesis equating the programs. It does not normalize blocking,
diverging or state-changing regions.

## Checking and source map

```sh
lake build --wfail +Silmaril.SSA.AssertionFlowcharts.Checks
```

[Examples](Checks.lean) import the developments and their proofs.
Open `Silmaril.SSA.AssertionFlowcharts`. The port keeps the original
`SSA` namespace. In the pinned source the relevant files are
`lean/SSA/Lab/Syntax.lean`, `lean/SSA/Tree/Dagger.lean`,
`lean/SSA/Run/Defs.lean` and
`lean/SSA/Ref/{Model,Term,Judge,Sound,Effect}.lean`.
Krishnaswami discusses iteration theories and guarded Kleene algebra
with tests in the cited §6.7. The proofs here require no completeness
theorem for either theory.
