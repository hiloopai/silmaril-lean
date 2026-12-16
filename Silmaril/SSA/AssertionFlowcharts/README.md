# Flowchart completeness in Neel Krishnaswami’s SSA calculus

**Neel Krishnaswami** wrote *ssa-v2*, the machine semantics and proof
rules used here, and posed C3 in `notes/lab-assertions.md` §6.4.
See also `notes/lab-assertions-ideas.md` §§6.2 and 6.7 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [pinned port](../../../docs/projects/ssa-krishnaswami.md).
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

**C3 fails if validity ranges over all interpretations of a given framed
instruction specification.** The example needs no data, tests or loops.
There is no claim that its equation is valid when the specification
itself varies. In particular C3 for freely varying state-changing
actions and tests remains open.

**C3 holds for pure transition loops**, including loops with diverging
inputs. In this fragment the proof needs neither instruction equations
nor discard.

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
arbitrary nested fixes or record labels to that syntax is still open.
The transition cannot inspect or modify the machine state.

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

[Examples](Checks.lean) import both fragments and their proofs.
Open `Silmaril.SSA.AssertionFlowcharts`. The port keeps the original
`SSA` namespace. In the pinned source the relevant files are
`lean/SSA/Lab/Syntax.lean`, `lean/SSA/Tree/Dagger.lean`,
`lean/SSA/Run/Defs.lean` and
`lean/SSA/Ref/{Model,Term,Judge,Sound,Effect}.lean`.
Krishnaswami discusses iteration theories and guarded Kleene algebra
with tests in the cited §6.7. The proofs here require no completeness
theorem for either theory.
