# Fair scheduling for Neel Krishnaswami’s concurrent SSA

**Neel Krishnaswami** wrote *ssa-v2*, including the scheduler, nominal
pools and the proposal *λ_lab with assertions: fork and join — a plan*,
`notes/lab-assertions-fork.md` §§4, 7 (stage 9), at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[permission and provenance notice](../../NOTICES/KrishnaswamiSSA/README.md).
The definitions, proofs and counterexamples in this extension are new.
The [pinned port](ssa-krishnaswami.md) is unchanged.

Import [`Silmaril.SSA.FairPools.Thms`](../../Silmaril/SSA/FairPools/Thms.lean).
Names below are in `SSA.FairPools`.

## Which infinite schedules count?

A thread is identified by its id. `Weak` gives a turn to any thread
continuously enabled on a suffix. `Strong` gives infinitely many turns to
each thread enabled infinitely often. `Strong.weak` proves the implication.
An unborn thread has no eligibility. If an id is reused, strong fairness
counts its occurrences together.

Section 4.2 draws on Ernst-Rüdiger Olderog and Krzysztof R. Apt,
[*Fairness in Parallel Programs: The Transformational Approach*](compilers/ssa-v2/papers.md).
Two rules must be distinguished.

- `Ageing` formalizes the note’s rule of decrementing only enabled
  competitors. `Ageing.weak` needs only finite populations on individual
  turns. `ageing_starvation` shows why the same proof cannot give strong
  fairness in general. Thread zero is eligible on even turns. All other
  threads stay eligible and one joins per turn. At turn `2k`, one of the
  `k+1` competitors present at turn `k` has escaped the last `k` choices.
  Its priority is at least as good as zero’s, so zero can lose every time.
  This example is an availability trace. Realizability by a particular
  fork/lock program is a separate question.
- `Scheduled` uses absolute natural deadlines. Choose an eligible id
  with least deadline and reset it to the next turn number plus an
  arbitrary natural delay. Give new ids such a deadline too. Weak mode
  forgets deadlines across gaps in eligibility. Strong mode retains
  them. Only finitely many ids have appeared at any finite time.
  After time `D`, nobody can enter the finite set with deadline at
  most `D`. Each selection from it removes a member.

`Scheduled.fair` proves soundness for every choice of delays and ties.
`scheduled_iff` proves completeness. The existence proof looks ahead
to the next selection before reset, or bounds the remaining eligible
turns if there is no such selection. Execution of the local rule needs
no lookahead. There is no population bound or probability distribution.

## Finite outcomes and divergence

`runFair` is a relational outcome handler. Its finite and infinite
executions check the local deadline rule. It uses the original
`St.enabled` and `Machine.withSched.Exits (turn …)`, with the source’s
freshness constraints. It does not construct a new effect tree with a
random action.

| Source claim | API | Scope |
| --- | --- | --- |
| §4.1, finite prefixes | `allowed_iff`, `History.allowed`, `History.extend` | Every finite enabled record is realizable. From its endpoint some finite extension can finish, fault, block or reach bottom, or a strongly fair infinite path preserves the recorded choices and endpoint. |
| §4.2, finite observations | `poolStep_iff`, `selects_iff`, `exits_iff`, `faults_iff` | Exact pool exits including bound names and world, and the same reachable faults. |
| §4.2, tree observations | `exitsTo_run_iff`, `faults_run_iff`, `Diverges.run`, `runFair_eq` | For an equivariant machine, only the inner divergence marker may be removed from the source outcome. Fresh results agree modulo nominal binding. Faults mask the result set. |
| §4.2, infinite runs | `diverges_iff`, `diverges_iff_fairPath`, `bottom_no_path` | A reachable bottom thread can diverge inside one turn. Excluding that possibility, divergence is exactly a fair infinite sequence of completed turns. A single bottom thread refutes the unrestricted equivalence. |

The extension theorem allows resampling delays to replay the prefix.
An infinite path witnesses fresh names per round. The theorem records
the enabled sets, choices and endpoint without specifying the earlier
delay values or a globally unique supply of names.

## Waiting obligations

`Weak.discharge` and `Strong.discharge` use a natural-number rank.
While pending, the rank cannot increase. A transfer of ownership or
a turn of the owner must decrease the rank or discharge the obligation.
The owner must be eligible throughout the wait (weak) or recurrently
if the wait persists (strong). A persistent obligation would stabilize
at a minimum rank with one owner, contradicting fairness. These are
trace lemmas. Program proofs must establish the rank and eligibility
conditions, including transfers at fork. There is no new separation
logic for ghost obligations.

## Check

```sh
lake build --wfail +Silmaril.SSA.FairPools.Thms
make check CHECK_TARGETS=+Silmaril.SSA.FairPools.Thms
lake env leanchecker --fresh Silmaril.SSA.FairPools.Thms
```
