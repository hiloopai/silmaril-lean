# Executable BPF semantics

[Defs](../../../Silmaril/Machine/BPF/Semantics/Defs.lean) and
[Thms](../../../Silmaril/Machine/BPF/Semantics/Thms.lean) connect
[Classic](Classic.md), [Extended](Extended.md), [Model](Model.md) and
[Verifier](Verifier.md). The namespace is `Silmaril.Machine.BPF.Semantics`.
The two VMs retain their distinct instruction sets, input conventions and
outcome types. All results here concern decoded programs.

## Choosing a domain

Pass an explicit `support : Program → Prop` and an input function. Support
can describe a syntax or platform restriction, or be `fun _ => True` to
study every typed program. The profiles admit no runs outside support.
A verifier's Boolean acceptance and a VM's declared domain are independent.
Choosing a narrow input type narrows every safety conclusion. In particular,
an empty input type gives no execution evidence.

For a requirement `ok : B → Prop`, `domain ok m` is the supported subset
where every allowed behavior on every input satisfies `ok`.
`specification ok a` supports exactly the acceptance set `a` and permits
every behavior satisfying `ok` there. The following laws connect the two
orders, with `≤` denoting Model refinement and `⊆` verifier inclusion.

* `refines_specification_iff` proves `m ≤ specification ok a ↔ a ⊆ domain ok m`.
* `domain_specification` recovers `a` exactly. With `ok := fun _ => True`,
  the domain is just support. With `ok := fun r => ¬ r.IsUB`, it is
  `safePrograms m`.
* `below_iff` identifies verifier order with **reversed** refinement on
  these specifications. `sound_iff` identifies soundness for `safePrograms`
  with Model soundness. `domain_antitone` transfers requirements from a
  specification to an implementation.

This antitone Galois connection concerns predicates and extensional profiles.
It gives no decision procedure for the largest safe set. Absence of UB
permits defined faults, divergence and blocked states. Use nonemptiness,
progress or stronger requirements separately.

## Single-thread execution

| API | Initial conditions | Finite observation |
| --- | --- | --- |
| `classicProfile support input` | Default Classic state, `input i` as socket environment | PCs of continuing instructions, then the full halt (including drop reason) or a UB tag |
| `extendedProfile support cfg env input` | `input i` as an Extended state with world | One tick per fetched step, including the terminal step, then the exit value and world, rejection reason or UB tag |

`classic_finite` and `classic_eval` characterize possible terminal results
by existence of sufficient fuel and by the bounded evaluator, respectively.
`classic_nonempty` and `classic_no_divergence` apply even to unchecked code.
`classic_safe_iff` quantifies over inputs and fuel. `classic_verify_sound`
lifts the existing Classic checker proof whenever support covers its accepted
programs.

`issue_step` equates the instrumented result with `Extended.step`.
`extended_finite` characterizes terminal results by the existence of a
fuel budget and runnable driver satisfying `Extended.Follows`. Only replies
actually used must be admitted. `extended_diverges` requires one infinite
chain of continuing `Extended.Step` transitions. Fuel exhaustion is
inconclusive. Both characterizations quantify existentially over traces.
They do not equate different executions merely because their labels have
the same length.

To lift a safety proof, use `extended_safe_iff` for runnable drivers or
`extended_safe_of_runs` for relational executions. With total replies,
`extended_nonempty` and `shared_nonempty` rule out empty behavior sets
on supported inputs. `extended_refines` and `shared_refines` compare
environments by inclusion with all other parameters fixed. Full-environment
safety implies restricted-environment safety. The helper example disproves
the converse.

## Shared execution

`sharedProfile` uses Model interleaving. Each instruction requests a step
with the program and cached thread state. `refresh` replaces the cached
world with the latest shared world **before** dispatch. The answer records
any actual helper or kfunc exchange and the complete VM step result.
The resulting world is committed as a unit. This detailed observation includes
internal state and UB reasons. It is not a userspace ABI.

This profile shares the whole memory, including stack addresses, packet
and host state. PC, registers and call metadata are local. Use it for
stack-free examples or explicit shared-address-space assumptions. It gives
no Linux private-stack isolation, weak memory, fairness or atomicity guarantee
for a real helper. Stopped threads cannot take another step. The Model
scheduler determines when a pending fault or UB ends the global run.

`turn` and `schedule` execute decisions with a fixed oracle and return
`none` on a disabled choice. A successful schedule may be a prefix.
`schedule_path` proves path membership under global oracle admissibility.
`schedule_allows` also requires support for all programs and a final result.
The relational profile can vary its choice at every instruction.

## Checks and references

[Vectors](../../../Silmaril/Proofs/Machine/BPF/Semantics/Vectors.lean)
check classic packet return, drop and scratch UB, extended exit, rejected
register write, a self-loop and a synthetic helper reply contract.
Two runnable schedules of move, 32-bit atomic fetch-add and exit swap the
returns 7 and 8 while leaving 9 in shared memory. This uses the actual
Extended memory and instruction evaluator. The helper has no Linux binding.

* [RFC 9669 §§4.3 and 5.3](https://www.rfc-editor.org/rfc/rfc9669.html#section-5.3)
  covers extended control flow and atomic operations, including `ADD | FETCH`.
* Linux v6.18 [filter.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/filter.h)
  and [bpf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h)
  are the UAPI references. The VM guides describe the decoded profiles.
  The scheduler, support predicates and UB classification are model choices.

Run these commands from the root with the pinned toolchain and dependencies.

```sh
lake build --wfail +Silmaril.Machine.BPF.Semantics.Thms +Silmaril.Proofs.Machine.BPF.Semantics.Vectors
lake env leanchecker --fresh Silmaril.Proofs.Machine.BPF.Semantics.Vectors
```
