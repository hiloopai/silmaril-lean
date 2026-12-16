# Separation contracts for Neel Krishnaswami’s λ_lab and SSA

**Neel Krishnaswami** wrote *ssa-v2*, including the calculi, separation
algebras, direct proof rules, nominal machines and standard heap programs
used here. The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party terms](../../../NOTICES/KrishnaswamiSSA/README.md),
[port guide](../ssa-krishnaswami.md) and
[release/acquire bridge](../ssa-ra-model-bridge.md).

These adapters let a contract name an actual source program and follow
it through compilation to scheduled execution. For a closed term, a
release/acquire contract holds **exactly when** the standard scheduler
contract holds and every admissible start admits the bridge’s visibility
certificate. This includes total correctness. For open terms the forward
transfer reserves the names in the inputs. The result applies to every
label type, including SSA programs with several exits.

The interpretations, categorical maps, correspondence proofs, extension
to open inputs, reflection and examples described below are new Silmaril
work. Rules and scheduler arguments adapted from the source are identified
below. The proofs reuse the public ports and bridge. This contribution
makes no changes or corrections to the upstream theorems.

## Choose a judgment

Names are relative to `Silmaril.SSA.SeparationInstitution`. Imported
Krishnaswami declarations are in `SSA`. Source paths below are relative
to `lean/SSA/` at the pin.

| Header | Source and contract |
| --- | --- |
| [Native.Machine](../../../Silmaril/SSA/SeparationInstitution/Native/Machine.lean) | `Run/{Defs,Holds,Frame,Sim}`, `Par/Safe`. `runs_iff` recovers `TripleM` in both modes. `Runs.frame` needs finite support of the frame and the whole postcondition. `shares_iff` recovers changing-frame safety. `Shares.inter` interleaves two threads with monotone posts. |
| [Native.Threads](../../../Silmaril/SSA/SeparationInstitution/Native/Threads.lean) | `Thread/{SafeD,SafeDTot}Laws`. `thread_iff` and `total_thread_iff` distinguish return from stop, retaining known names at both and the final lockset in total mode. Both judgments frame. |
| [Native.Refined](../../../Silmaril/SSA/SeparationInstitution/Native/Refined.lean) | `Ref/{Judge,Sound}`. `holds_iff` and `sound` cover the four forms of `Judg`. Equations include agreement of framed outcomes. Region and label typings use the source entry and exit effects. |
| [Concurrent.Equations](../../../Silmaril/SSA/SeparationInstitution/Concurrent/Equations.lean) | `Conc/{Judg,EqSem,Sound,EffStd}`. `valid_iff` interprets `CJudg.Valid`. `sem_iff` interprets `CJudg.Sem` with the chosen equality for each flag. `soundOn` transports `CDerOn.sound` including equations. |
| [Concurrent.Rules](../../../Silmaril/SSA/SeparationInstitution/Concurrent/Rules.lean) | `Conc/{Thread,ThreadTot,Step,StepTot}`. Dynamic ownership rules, adapted at the premises and conclusion. `Region.frame`, `Label.frame` and `frame_formula_iff` connect native framing to the institutional connective. |
| [Concurrent.Languages](../../../Silmaril/SSA/SeparationInstitution/Concurrent/Languages.lean) | `Conc/Embed`, `Lex/Syntax`, `Ord/Strict`. `lab` uses `LTm.emb` on regions and labels. `lexical` uses `Rgn.tr`, `strict` uses `SRgn.rgn`, and `ordinary` uses an entry dominance derivation. `ordinary_hom` identifies the direct nesting map with the route through strict syntax. |

In a concurrent typing, safety and the effect predicates are separate
readings of the same sentence. The resource includes the obligation
token. Partial safety existentially hides the final lockset. Total safety
preserves the ambient obligations when the input owns no token. Read-only
effects preserve the token. In an equation, `Valid` checks only the safety
of both sides. `Sem` also uses a relational contract naming the pair of
terms and bounds the support of the exit part by the known names.

## Why compilation preserves consequence

The [generic presentation](ssa-separation-institution.md) supplies the
sentence syntax and reduct. [Native.Thms](../../../Silmaril/SSA/SeparationInstitution/Native/Thms.lean)
fixes a local judgment `J` on inputs, code, owned resources and exits.
`Native.resource` retains the source carrier, join and unit.
`sep_star` equates the two separating conjunctions.

`Native.inst J` is an institution over the slice of signatures linked to
the native vocabulary. A predicate name can denote a different set at each
input. A program name can be an entire typed term. A signature map must
commute with the links. The model category is discrete on inputs, and
reduction keeps the input. Thus every source model has a preimage.
`linked_satisfaction` proves invariance under substitution, and
`entails_iff` preserves and reflects consequence with arbitrary premises.
`translate_id`, `translate_comp`, `stage` and `map_contract` support
composing lowerings. `implemented_iff` handles a single named program.

This result is relative to the chosen interpretation and input and exit
sorts. The links take terms with binders as names. Translation through
binders and loops comes from the source compiler. Consequence reflection
does not require its term map to be injective. It does not assert
completeness of a proof calculus or equality across unrelated models.

## From a derivation to a run

1. For typing without either equality-to-effect rule, apply
   `Concurrent.valid_std`. Its premises are equivariance, no invention
   of names, the source support laws W1 and W2, local actions and valid
   operation specifications. For other rule sets use `soundOn` and
   `Sem.valid`. Supply the generator predicates, the laws if the law
   rule is enabled, and preservation of effects if either effect-transfer
   rule is enabled.
2. Use the safety component of the resulting typing, or build it directly
   with `fork_part`, `fork_tot`, `join_part`, `join_tot`, `detach`,
   `newlock_part`, `newlock_tot`, the acquire and release rules,
   `destroy`, `new`, `op` and `opFresh`. Fork and lock creation need
   precision. Total transfer into a child or free lock excludes held
   resources. Total join and acquire check the level against the caller’s
   obligations. Detach needs an empty return resource. Destruction needs
   full permission. `new` introduces a fresh name. A heap allocation is
   an operation with its own specification.
3. For closed single-exit programs, [Concurrent.Thms](../../../Silmaril/SSA/SeparationInstitution/Concurrent/Thms.lean)
   gives `run_partial` and `run_total` in the thread machine `I.Mt` with
   scheduler. Start with empty tokens and top-level empty obligations.
   The total rule requires these obligations back at the exit.
   `scheduled_exit` produces an actual finite exit on every compatible
   whole state given no invention of names and W1.

## Release/acquire

There are two useful interpretations.

- [ReleaseAcquire.Views](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Views.lean)
  uses Krishnaswami’s `RA.WStore` directly. Even disjoint stores must
  have mutually compatible views and message histories. `sync` and
  `unsync` merge and split the current view. `with_lock`, `write_read`
  and `share` use `Model/{RAModel,RALock}` for critical sections and
  sharing the resources of free locks.
- [ReleaseAcquire.Contracts](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Contracts.lean)
  uses the bridge scheduler for the standard signature. A model supplies
  the root, whole memory and frame. Only the heap splits. `Start.admits`
  requires well-formed histories, the split, initial visibility of the
  owned part and reservation of the input names. The frame may be stale.
  `runs_iff` gives the bridge’s `Correct` or `Total` at **every** such
  start. The exit post uses the original frame up to bound-name renaming.
  Totality also excludes divergence and stuck pools and provides a
  completion from every reachable prefix.

[ReleaseAcquire.Languages](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Languages.lean)
extends the argument of `Conc/Closed` to inputs with finite support and
arbitrary exits. `region` and `label` instantiate the native safety
reading at the input. Total execution needs `Discharged` at every exit.
`compiled_region` and `compiled_label` retain the source name, and
`ordinary` handles direct nesting. `closed_partial` and `closed_total`
use the bridge’s single-exit results directly.

In [ReleaseAcquire.Thms](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Thms.lean),
`runs_iff_standard` works in both modes for empty required name sets.
Every standard heap split can then be realized by an initial history.
Reflection composes equalities of bound results. To reflect absence of
deadlock, it realizes a reachable stuck pool up to a permutation and
transports the stuck test. Deadlock is absent from the observation function.
`Runs.observations` compares outcomes at every reachable prefix.
`Runs.frame` uses the exact comparison, support of the frame and post,
and downward closure of visibility. We make no claim of unconditional
standard behavior for unsynchronized accesses, equality of raw histories,
or automatic transfer of source effect and equation laws to weak memory.

## Private CAS words

[ReleaseAcquire.Spin.Thms](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Spin/Thms.lean)
compares the release/acquire lock table with the
[bridge’s private compare-and-swap words](../ssa-ra-model-bridge.md).
Names are under `ReleaseAcquire.CAS`. This is a new institutional
comparison for stage 8 of Krishnaswami’s `lab-assertions-fork.md`.
The implementation, probe semantics and simulation are the bridge’s.

- `partial_iff` preserves and reflects the visibility certificate,
  reachable fault exclusion and the framed nominal postcondition.
- `advancing_iff` compares divergence by advancing turns or a divergent
  thread with divergence in the table scheduler. `total_iff` additionally
  checks the stuck test and completion at **every** private-word prefix.
  Both directions apply to arbitrary representations of the decoded pool.
- `execution_eq` and `institution_eq` identify the interpretations and
  their institutions on all links using these observations. `compiled_iff`
  retains the source name. `implement` gives the contract at any concrete
  initial representation, with the same entry conditions as the table.

For a pool with `Progress`, unrestricted divergence is possible **iff**
a failed probe is reachable (`Progress.diverges_iff`). Weak fairness of
advancing turns, including message selection, rules out every infinite
step path (`no_fair_path`). Completion is existential. The theorem does
not guarantee that an unfair execution completes.
[The examples](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Spin/Examples.lean)
apply the implementation theorem to Krishnaswami’s fractional-lock
program for every well-formed initial history. `unfair_poll` uses the
bridge’s free/held/free word to exhibit unrestricted divergence without
advancing divergence.

## Whole-cell memory dialects

The [typed memory transfer](../ssa-typed-memory.md) connects the standard
model on natural-number names to the
[whole-cell dialects](../ssa-memory-dialects.md). The whole-cell history
model and the release/acquire scheduler above have different state spaces
and different transfer theorems. The following interpretation is relative
to the direct `Silmaril.SSA.MemoryDialects.Typed` interface. It keeps
the source heap as the resource and checks the dialect heap via the decoder.

[Dialects.Thms](../../../Silmaril/SSA/SeparationInstitution/Dialects/Thms.lean)
selects sequential consistency (SC), total store order (TSO) or
release/acquire (RA). Each has three settings for undefined behavior
(UB). They add no outcomes, add arbitrary outcomes after a write/write
race, or do so after any ordinary conflict.
`Contract b p lower t P Q` names the program `t`, with the source pool
`lower t i` and heap predicates at each input `i`. It tests every
compatible frame and every **conflict-free** scheduled word with an
observed endpoint.

- `execution_iff` and `contract_iff` recover `Typed.Sound`, which
  quantifies over all bases and policies. Any such endpoint on a
  conflict-free word has an SC realization. Every selected base and
  policy admits that realization. Hence `institution_eq` gives equality
  on all linked signatures and sentences for these guarded readings.
- `Contract.program` needs freedom from races on the SC-feasible
  scheduled prefixes. `Contract.owned` instead needs an ownership
  certificate just for the observed word. Both require an actual
  `Schedule`, a compatible frame, a decoded initial heap and a
  `Base.observe` endpoint. The resulting `Guarantee` checks the final
  decoding, genuine replies, source reachability and fault freedom at
  the endpoint. If the pool is done it also gives a source exit and the
  framed nominal postcondition.
- `Contract.frame` frames a dialect contract directly. It uses finite
  support of the additional frame at each input. The adaptation of
  Krishnaswami’s `Run/Frame` proof takes the support of the postcondition
  from the particular exit’s avoidance witness. The word and the whole
  state stay fixed when reassociating the frame.
- [Dialects.Languages](../../../Silmaril/SSA/SeparationInstitution/Dialects/Languages.lean)
  gives `standard_valid` for all standard typing rules, then `region`,
  `label`, `compiled_region`, `compiled_label` and `ordinary`.
  `total` preserves the precise exit predicate and excludes divergence
  and deadlock **in the source pool**. These results do not establish
  progress of dialect executions or derive race freedom from typing.

[Dialects.Programs](../../../Silmaril/SSA/SeparationInstitution/Dialects/Programs.lean)
removes the conflict filter on canonical starts with no auxiliary cells.
`Program` tests every observed word, including endpoints added by the
selected UB policy. It also has a direct frame rule. `Program.of_full`
and `Program.sc` compare contracts in the reverse direction to
observation inclusion, with no race-freedom premise. `program_iff_sc`
and `Contract.all_words` require `RaceFreeOn` at the program’s
admissible starts. `guarded` obtains it from the direct structural check
on the erased tree.

`full_iff` gives an exact criterion for **any** base under the full
conflict policy. The program must satisfy its SC contract with no UB
and `RaceFreeOn`. For necessity, a race on a feasible SC prefix would
allow the very same scheduled word to end with two different decoded
heaps. Both would have to equal the one scheduled store. This argument
even works for a universal postcondition. `full_institution_eq` lets
the base vary in arbitrary sentences and premises under this policy.

[Dialects.Examples](../../../Silmaril/SSA/SeparationInstitution/Dialects/Examples/Thms.lean)
exhibits a nonempty finish schedule and a framed guarantee at either SSA
exit for every base and policy. It also gives contracts for Krishnaswami’s
fractional-lock and fork/join programs. `protected_program` and
`joined_program` apply the direct race-freedom results to cover all
words and outside heaps on canonical starts. The
[direct witnesses](../../../Silmaril/SSA/MemoryDialects/Typed/Examples/Thms.lean)
include both orders of the critical sections. `joined_value` also
handles an arbitrary decoded world with an ownership certificate.
A completed execution of the fork/join program then returns one.

`detached_program` covers the two-lock example. Every scheduled tree
action is a synchronization. Even with two free locks, all cells can
keep their original owners. `detached_runs` constructs a complete
schedule with distinct lock names on **any** outside heap. Main forks,
detaches and retires. The child creates both locks, destroys them in
reverse order and finishes. All nine interpretations admit the same
endpoint and the heap is unchanged.

These comparisons concern finite words and observable endpoints. They
do not identify intermediate buffers or views. The direct model reserves
freed addresses as tombstones, disallows reuse of thread and lock
identifiers and treats auxiliary CAS as a separate action.

## Examples and references

[Dynamic.Thms](../../../Silmaril/SSA/SeparationInstitution/Dynamic/Thms.lean)
proves total validity of a detached child that creates two simultaneously
live locks with empty invariants and destroys them in reverse order.
`exits` proves existence with any initial heap as frame. `protected_valid`
uses Krishnaswami’s `Std/ExampleLock` derivation, including cell allocation,
fractional lock ownership, protected read and write, join and free.

[ReleaseAcquire.Examples.Thms](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Examples/Thms.lean)
proves total execution for both programs, including starts with earlier
history. `choose_den` and `choose_total` cover a lexical SSA case with
two different exit tags. `use_after_free` refutes every partial contract
for the bridge’s free-then-read term from an owned cell.

The relevant notes are `lab-assertions.md`, `lab-assertions-theory.md`,
`lab-assertions-par.md` §§6–10, `lab-assertions-fork.md` and
`concurrent/{syntax,model,equations,theorems,proofs-safety,lean}.md`.
For the institution and stepwise safety background see the
[references](ssa-separation-institution.md#references-and-checks).

## Checking the adapters

From the repository root in Bash, with the pinned dependencies, run

```sh
p=Silmaril.SSA.SeparationInstitution
roots=("$p".{Native.Refined,Native.Threads,Concurrent.Equations}
       "$p".{ReleaseAcquire.Views,ReleaseAcquire.Spin.Examples,Dialects.Examples.Thms})
lake --wfail build "${roots[@]/#/+}"
for m in "${roots[@]}"; do lake env leanchecker --fresh "$m"; done
bash scripts/check-layout.sh
```
