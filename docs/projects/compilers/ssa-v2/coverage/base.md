# Base λ_lab with assertions

[Neel Krishnaswami][notice] wrote *ssa-v2* and the original Lean development.
This supplement compares `lab-assertions.md` (Base), `lab-assertions-theory.md`,
`lab-assertions-proof.md` and `lab-assertions-lean.md` at
`80df7eaef18731316a51ccf036a32b6eb662b033`. Theory and Proof use the same
numbers. The additions in `BaseObservations` are new Silmaril proofs. They leave the port and its
rule table unchanged.

## Where the informal readings differ

Use [`SSA.BaseObservations`][api]. In the ghost tests, a partial triple
allows blocking but excludes faults in **every** compatible frame.
The postcondition has a finite support `D`. The environment can supply
that support. W1 says the support of a join is the union of both supports.

| Source | Checked result |
|---|---|
| Base §§1.1, 8, pure addresses | [Names][names] proves `address_identity`, `no_location_constant` and `address_test` for finite permutations of infinite atoms. A binary test with discrete output sees only equality. A map to numbers **can be constant** (`discrete_constant`). |
| Base §1.3, Theory §§0.6, 5.1, Lean §3 | `finite_or_cofinite` and `cofinite_iff` test names outside the supports of the family **and the current state**. Freshness of a name for a value is pure. Quantifying a spatial assertion need not give a pure assertion (`cofinite_emp`). `extension_exact` uses extendibility of finite heaps. `unsupported_union` explains the need for arbitrary sets in the proposed complete lattice. |
| Base §3.8, inhale | [`inhale_iff`][ghost] tests each compatible addition whose private names avoid the owned input and `D`. W1 suffices. The printed wand is sufficient, exact for additions with no private names, and **strict** in general. In `wand_strict` a location-valued inhale of emp can promise to avoid a public name. The ordinary wand rejects every input. |
| Base §3.8, exhale and observe | `exhale_framed`, `observe_framed` require an owned split and test every split of every extension, preserving the frame. `Names.frame_witness` refutes both unrestricted tests on the owned heap alone. With determinate removal or functional observation, `split_exhale`, `split_observe` and the corresponding `_iff` theorems recover the printed tests. Removal checks the remainder. Observation checks the original part. |
| Base §§3.8, 4.8, allocation | `Names.allocation_iff` compares the **single** inhale of a cell with allocation. They agree exactly when the address must be fresh for the payload or all payload names are already occupied. An unoccupied pointer can otherwise become its own address (`pointer_exception`). The [two-step new/inhale law][resources] avoids this problem. |
| Base §4.8, Lean §5 | `Names.new_inhale_iff` proves necessity of surjectivity of `ofName` already at the empty context and emp with immediate return. The port proves sufficiency for arbitrary continuations. |
| Base §8, Theory §8.4 | [FractionalInhale][fractional] proves that compatible half shares can block inhale when the common pointer differs from the known address. This heap satisfies W1 and violates W2. |

## Two semantic correspondences

**Replacement, Base §4.10, Proof §6.2.** [`Vector.replace_then`][replace]
compares a total nonblocking producer with exhale, generation of any
finite number of names, and inhale. Both feed the same partially typed
caller under a frame. The input is strictly exact. At every assignment of the name parameters,
the postcondition admits at most one result/state pair. `outputs_unique_iff`
recovers exactly the two printed tests. `hidden` quantifies over actual
distinct atoms outside the environment support. The machine needs
equivariance, no invention and W1. With no new names, `replace_zero`
requires only determinate removal (precision for unit). The [heap version][vector]
also puts the caller inside the binders. The port's syntactic
`Der.replace` still binds one name and requires endpoint typings.

**M12, Theory §6.4.** [`Local.represents_iff`][local] identifies
exact framing and a singleton successful outcome at a finite heap with
representation there by a unique total heap-monad element. Its global
realiser retains an extra copy of the owned output heap. Forget that copy
when comparing with the machine. `outcome_iff` tests all compatible
frames, forcing every new key to be private. `typed` uses [`m12`][m12]
with I9, totality and both nonblocking and deterministic grades.
`standard` discharges the machine hypotheses. This is pointwise in the
environment and input. It does not identify two Kleisli categories.

## Loops and erasure

- **S1, Base §§1.4, 6.1, Theory §1.2.** [`Shape.erase_into`][shape] checks
  pure values against the retained variables under each binder. Assertions
  can use the deleted variables. `erase_exists` produces a scoped λ_lab
  term for either syntactic sort, independently of the refinement. Parallel
  composition is outside this grammar. Erasure preserving behavior is the
  separate [S12 question][refinement].
- **Base §3.10, M5↓.** [`Countdown.entry_total`, `wellFounded_back`,
  `no_natural_variant`][countdown] check the unbounded initial choice.
  Pure countdown rounds need no action steps. No natural rank works even
  on one heap. `deterministic_variant` needs a well-founded relation with
  at most one successor.
- **Base §§4.6, 6.2, M6/M6′.** `drain_simulation` verifies both invariant
  triples, the total simulator and the square on every frame.
  `progress_needed` separates divergence of the silent loop from an empty
  outcome set when the countdown blocks at zero. `discarded_simulation`
  tests a simulator that itself blocks. In [Theory §3.12][actions] the
  countdown **exits** at zero and the first body is nondeterministic.
  Neither example contradicts the repaired alternatives of §3.11.
  `repeat_unfold` and `repeat_bottom` explain why uniqueness needs decrease.

## How to use the earlier comparisons

| Interval | Scope and exceptions |
|---|---|
| Base §§2–4, Theory §§1, 6 | [Rules][rules] and [refinement][refinement]. Shape is intrinsic. The consequence rule **shrinks** the input set. [`der_single`, `der_iff_noFrame`, `op_generation`][structure] use effect substitution, frame stability, and structural laws respectively. Generation excludes invariant and effect transfer rules. S10 uses one inductive judgment. [`Der.sound`][sound] needs equivariance, no invention, W1–W2 and valid contracts and axioms. Equality requires both partial endpoint typings. S8 has a stronger standard-heap inclusion, S9 a fixed-model separation. |
| Base §§5–6.3, Theory §§2–6 | [Executions][actions] cover restriction, order, iteration, outcomes, behavioral effects and the superseded unrestricted-inhale and witness-tree claims. Compare binder sets only on the support of the result ([`Res.mk_inter_supp`][restriction], Lean §5). [Ghost laws][resources] distinguish validity from derivation. I9 alone does not certify freshness flags or prevent freeing space. [`specified_iff`, `distinct_implementation`, `rigid`][rigid] delimit §5.1 uniqueness for the specified heap actions. The contracts fix successful inputs. Forcing faults on missing cells needs more, such as persistence on every safe input. |
| Base §§6.4–9, Theory §§7–9 | [Completeness][complete] distinguishes C0's expressive signatures, C1's model class, validity-only versus typed C2, C3's action assumptions and C4's typing obstruction. [H1–H4](../comparisons/data-implementation.md) allow different data and logical sorts. Transport derivations with exact axiom images. Compare sequential outcomes on safe source inputs. A [private reset][implementations] alone fails for arbitrary clients. Neither theorem gives unrestricted syntactic simulation. |
| Lean §§1–5 | The abstract assertion algebra is a design proposal. The port uses equivariant predicates on states, signature types for witnesses, semantic entailment and three effect predicates. The early status report predates §5 and the later proofs. Its parallel and threaded inventory belongs to the [separate comparisons][parallel]. |

For S2, S4, S7, S13, Theory §§1.8–1.9 and primitive exchange use the
[rule-specific decisions][release]. The [dead-store counterexample](../../ssa-dead-store-premise.md)
checks the withdrawn single-value premise and the lost exit after a write.
The semantic counterexamples do not establish derivability of the premises
of the superseded rules. A separate syntax for arbitrary higher-order logic
and a general characterization of erasable programs are not supplied.

## Reproduce

The [examples][examples] use just the public header.

```sh
lake --wfail build +Silmaril.SSA.BaseObservations.Examples
lake env leanchecker --fresh Silmaril.SSA.BaseObservations.Examples
make check CHECK_TARGETS=+Silmaril.SSA.BaseObservations.Examples
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BaseObservations/Thms.lean
[names]: ../../../../../Silmaril/SSA/BaseObservations/Names/Thms.lean
[ghost]: ../../../../../Silmaril/SSA/BaseObservations/Ghost/Thms.lean
[shape]: ../../../../../Silmaril/SSA/BaseObservations/Shape/Thms.lean
[countdown]: ../../../../../Silmaril/SSA/BaseObservations/Countdown/Thms.lean
[examples]: ../../../../../Silmaril/SSA/BaseObservations/Examples.lean
[structure]: ../../../../../Silmaril/SSA/BaseStructure/Thms.lean
[sound]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Thms.lean
[m12]: ../../../../../Silmaril/SSA/LocalOutcomes/Typing/Thms.lean
[local]: ../../../../../Silmaril/SSA/BaseObservations/Local/Thms.lean
[restriction]: ../../../../../Silmaril/SSA/Krishnaswami/Nom/Restriction/Part4/Thms.lean
[rigid]: ../../../../../Silmaril/SSA/HeapTypicality/Thms.lean
[fractional]: ../../../../../Silmaril/SSA/FractionalInhale/Thms.lean
[replace]: ../../../../../Silmaril/SSA/BaseObservations/Vector/Thms.lean
[vector]: ../../../../../Silmaril/SSA/VectorTypicality/Continuation/Thms.lean
[resources]: ../comparisons/resources.md
[actions]: ../comparisons/actions.md
[rules]: ../comparisons/rules.md
[refinement]: ../assertions.md#refinement
[complete]: ../assertions.md#morphisms
[implementations]: ../comparisons/implementations.md
[parallel]: ../comparisons/parallel.md
[release]: ../release.md#what-the-rules-claim
