# Typed Hoare judgments for SSA and concurrent separation logic

[**Neel Krishnaswami**][notice] wrote the calculi, nominal machine,
separation rules, standard heap model and fork/join proof used here.
The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
Silmaril supplies the [typed Hoare interface][generic], the adapters and
proofs below, and the [release/acquire bridge][bridge].

## Use one CSL derivation twice

Krishnaswami’s [`Std.prog1`][source] allocates a cell containing 0 and
transfers ownership to a child that writes 1. The parent joins, reads,
frees the cell and returns 1. The [typed client][examples] packages
`Std.prog1_der .tot` once as `Examples.fork_join_deriv`.
`Examples.can_start` witnesses the empty owned heap at entry.

Save this as `Client.lean`. The last example extracts a finite scheduler
exit beside **any** initial heap frame.

```lean
import Silmaril.SSA.TypedHoare.Examples

open SSA SSA.SepAlg Silmaril.Logic.Hoare.Typed
open Silmaril.SSA.TypedHoare Silmaril.SSA.TypedHoare.Examples

example : TotalCorrectness (scheduler ℕ) (start ℕ) Std.prog1
    (Concurrent.exit (result ℕ)) := fork_join ℕ

example : PartialCorrectness (ra ℕ) (start ℕ) Std.prog1
    (Concurrent.exit (result ℕ)) :=
  (total_iff_le_wp.mpr (fork_join_ra ℕ)).toPartial

example (g : Heap ℕ) :
    ∃ B x w, (Std.model ℕ).Mt.withSched.Exits
      (Concurrent.scheduled Std.prog1 PUnit.unit) g B x w :=
  Concurrent.total_exit (threads ℕ) (fork_join ℕ) (can_start ℕ)
    (join_comm (join_emp g))

#print axioms Examples.pass_wp
#print axioms Open.no_post_independent_must
#print axioms Completion.after
#print axioms Examples.fork_join_ra
```

```sh
make check CHECK_TARGETS="+Silmaril.SSA.TypedHoare.Examples"
lake env leanchecker --fresh Silmaril.SSA.TypedHoare.Examples
lake env lean -DwarningAsError=true Client.lean
```

## Select the code and model

Import [`Silmaril.SSA.TypedHoare.Thms`][all] and open
`Silmaril.SSA.TypedHoare`. A [`Frontend`][frontend] records the
input context, exit type and translation of each source program.
Use `Sequential.embed I` or `Concurrent.embed T` for `embed` below.

| Source code | Frontend |
|---|---|
| Refined region, including ghost or thread operations | `Sequential.refined I` or `Concurrent.refined T` |
| λ_lab region | `Frontend.lab embed` |
| Lexical SSA | `Frontend.lexical embed`, also `Sequential.lexical I` or `Concurrent.lexical T` |
| Strict SSA | `Frontend.strict embed` |
| Ordinary SSA blocks | `Frontend.ordinary embed d`, with entry dominance derivation `d` |

Use `Sequential.logic F`, `Concurrent.logic F` or
`ReleaseAcquire.logic F` explicitly. For sequential or unrestricted
concurrent execution, `logicFor F.program F` also works with a
concrete frontend such as `Concurrent.refined (Std.thr ℕ)`.
Lean looks up the instance by the frontend and checks that the
program matches `F.program`.

When naming the program separately, use the **model as key**.
For example, `logicFor (Program.of (Concurrent.Region T))
(Concurrent.model (Concurrent.refined T))` selects the same logic.
Instance search with the frontend alone can fail here even though
the two program expressions are definitionally equal. The
[public clients][examples] check both forms by `rfl`. To select
release/acquire, use `ReleaseAcquire.model F` as the key.

The ordinary SSA frontend has unit indices, for which the generic
`Plain` judgments supply both arguments. All guarantees concern the
selected lowering. See also [composition and transport][transport].

## Scheduled and sequential correctness

Preconditions are sets of immutable environments paired with owned
resources. `pre` builds such a set from a family and `slice p γ`
recovers the owned inputs at `γ`. Posts can depend on the initial
environment and cover every typed exit tag.

* [`Sequential`][seq] interprets a refined region on `I.M`.
  [`Concurrent`][con] initializes a pool and runs the unrestricted
  scheduler on the [typed ghost machine][mt] `I.Mt`. It imposes no
  fairness assumption.
* `partial_iff` and `total_iff` identify the generic judgments with
  Krishnaswami’s [machine triples][triples] at every environment.
  Safety excludes reachable faults. Every exit must preserve the frame
  and satisfy the post up to renaming bound private names. Total
  correctness excludes blocking and divergence, including reaching ⊥.
* `le_wlp_iff` and `le_wp_iff` identify the entailments with the
  existing institutional execution contracts. `partial_frame` and
  `total_frame` require finite support of the frame predicate and post
  at each input. Arbitrary sets need not have such support, so these
  logics do not register unconditional post weakening.
* `Sequential.mem_wlp_ret` and `mem_wp_ret` compute both predicates
  at an immediate jump by substituting the exit value. `Examples.pass_wp`
  calculates WP for a lexical branch forwarding its input unchanged.
* `total_completion` proves a finite exit exists from **each** reachable
  prefix. [`Completion.after`][completion] strengthens the
  [original existence argument][existence] by allowing support to grow
  by all names a step shows. It needs no bound on name invention.
  Possible completion alone cannot exclude divergence. See the
  [single-entry counterexample][generic].

## Open threads and obligations

[Open CSL][open] uses the original equivariant assertions on heap parts,
thread and lock tokens, and level obligations. `Open.partial_iff` and
`Open.total_iff` characterize `CValidReg` and `CValidRegT` by
entailment of `Open.wlp` and `Open.wp`. The construction tests all
finite name permutations. `entails_interior` shows that this gives the
largest equivariant assertion contained in the raw predicate.
`Open.wp_jump` computes substitution. Both transformers are monotone
on exit assertions and admit a frame rule under W1.

Why separate judgments here? In the [liberal exit][postd] the set of
obligations is existential. The [total exit][postt] checks the actual
set. An immediate return entered with no obligations satisfies the
liberal check for an exit demanding the singleton level 0. The total
check accepts the empty set and rejects that singleton.
`Open.no_post_independent_must` proves that even this one program and
input cannot factor open total validity into liberal validity and
a test independent of the exit assertion.

`Concurrent.entry` starts with no thread or lock tokens and no
outstanding obligations at the maximum level. `Concurrent.exit`
allows leftover resources beyond the root's postcondition.
`Open.close_wlp` and `Open.close_wp` give sufficient preconditions
for the scheduler. The total rule requires `Discharged` on all root
exits at that level. `Discharged.arr` and `Discharged.prod` handle
empty obligation tokens and multiple exits. No converse is asserted.

## Proofs and release/acquire

The `proofs` bundles retain the source derivation, effect annotation
and exact projected post. They allow restriction of the input set.
`Sequential.sound` requires equivariance, no invention by the base
machine, W1/W2 for resources, valid primitive specs and sound equation
assumptions. `Concurrent.sound` requires equivariance, no invention,
W1/W2, valid primitive specs, a nonempty formula type and local
base actions. It admits the rules in `CRule.NoEqEffect`, which excludes
effect transport across region and label equations. The [standard
instances][all] discharge the model assumptions. These are soundness
results. They do not generate derivations from semantic weakest
preconditions.

[`ReleaseAcquire`][ra] uses the same standard CSL derivations.
It quantifies over [admissible starts][starts], including existing
histories, with well-formed memory, reserved input names, a compatible
frame and visibility of the owned heap. `entry_exists` constructs a
start for every root, finite name set and owned heap.
`partial_transfer_iff` and `total_transfer_iff` show exactly what
a scheduled triple still needs for this bridge contract at each start
— a pool certificate with visibility and support invariants.
`wp_at` yields fault freedom, the framed post, no divergence, no
reachable stuck pool and completion from every prefix. This result
is specific to the bridge's memory semantics.

[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
[generic]: typed-hoare.md
[transport]: hoare-transport.md
[bridge]: ../../Silmaril/SSA/RAModelBridge/Defs.lean
[source]: ../../Silmaril/SSA/Krishnaswami/Std/Example/Thms.lean
[examples]: ../../Silmaril/SSA/TypedHoare/Examples.lean
[all]: ../../Silmaril/SSA/TypedHoare/Thms.lean
[frontend]: ../../Silmaril/SSA/TypedHoare/Defs.lean
[seq]: ../../Silmaril/SSA/TypedHoare/Sequential/Thms.lean
[con]: ../../Silmaril/SSA/TypedHoare/Concurrent/Thms.lean
[mt]: ../../Silmaril/SSA/Krishnaswami/Conc/Mach/Thms.lean
[triples]: ../../Silmaril/SSA/Krishnaswami/Run/Defs/Defs.lean
[completion]: ../../Silmaril/SSA/TypedHoare/Completion/Thms.lean
[existence]: ../../Silmaril/SSA/Krishnaswami/Run/Sim/Thms.lean
[open]: ../../Silmaril/SSA/TypedHoare/Open/Thms.lean
[postd]: ../../Silmaril/SSA/Krishnaswami/Conc/Valid/Defs.lean
[postt]: ../../Silmaril/SSA/Krishnaswami/Conc/ValidTot/Defs.lean
[ra]: ../../Silmaril/SSA/TypedHoare/ReleaseAcquire/Thms.lean
[starts]: ../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Defs.lean
