# Two-counter arithmetic macros

Reusable program fragments for the two-counter machines of
[`CounterMachine.Two`](counter-machine.md), with exact contracts, and their composition
into the divisibility branch a Gödel-encoded counter needs.

[`Macros.Defs`](../../../Silmaril/Computability/CounterMachine/Two/Macros/Defs.lean) ·
[`Macros.Thms`](../../../Silmaril/Computability/CounterMachine/Two/Macros/Thms.lean) ·
[`Macros.Examples`](../../../Silmaril/Computability/CounterMachine/Two/Macros/Examples.lean)

## Layouts and contracts

A fragment is described by a *layout*: the states it occupies in a host machine,
together with what that machine's table does at those states. Loop states are pinned by
table equations; a push chain is pinned by a run contract (`push_spec`: it adds `d` to a
counter in exactly `d` instructions and returns to the loop), so any concrete chain of
states realizing it will do. The contracts then hold for every host machine carrying the
layout, and the concrete machines are instances rather than special cases.

Every contract is one equation on `runFrom` at an exact instruction count:

```
m.runFrom (cost …) ⟨entry, a, b⟩ = some ⟨exit, a', b'⟩
```

so a single statement fixes the entry configuration, termination with its exact cost,
the exit state, and both counter contents at the exit — the scratch counter's
restoration included, not left as a side remark.

## The macros

| Macro | Contract | Cost |
|---|---|---|
| `DrainA m d` | `(a, b) ↦ (0, b + d * a)` | `drainCost d a = a * (d + 1) + 1` |
| `DrainB m d` | `(a, b) ↦ (a + d * b, 0)` | `drainCost d b` |
| `Mul m k` | `(a, b) ↦ (b + k * a, 0)`, so `(a, 0) ↦ (k * a, 0)` | `mulCost k a b` |
| `DivMod m d` | `(a, b) ↦ (0, b + a / d)` at exit state `stop (a % d)` | `divModCost d a` |
| `DivBranch m d` | `d ∣ a`: `(a, 0) ↦ (a / d, 0)` at `positive`; else `(a, 0) ↦ (a, 0)` at `negative` | `divisibleCost d a`, `indivisibleCost d a` |

`drainA_runs`, `drainB_runs`, `mul_runs`, `mul_runs_of_empty`, `divMod_runs`,
`divBranch_positive` and `divBranch_negative` are those contracts.

Two points of substance:

- **The remainder lives in the control state.** A machine using both counters has
  nowhere else to put it, and a finite control has room for `d` exit states. `DivMod`'s
  exit state *is* the remainder: `stop (a % d)`. This is what makes Minsky's division
  argument work, and the contract says it exactly.
- **The negative branch leaves no trace.** `divBranch_negative` returns the counter to
  `a`, not to something congruent to it: the rebuild computes `d * (a / d)` by draining
  the quotient at `d` per unit, then adds the remainder the exit state already names,
  and `Nat.div_add_mod` closes it. A divisibility test that damaged the counter would
  be useless for an encoded counter, so this is the load-bearing half.

## The counter swap

`swapMachine` exchanges the two counters' roles. `step_swapMachine` shows it commutes
with `step`, which makes it an instance of the simulation transfer already proved in
[`CounterMachine.Thms`](counter-machine.md) — so `runFrom_swap` carries exact runs
across, and `DrainB` is derived from `DrainA` through it (`swappedDrainB`) instead of
being proved by a second induction. The swap is also a behaviour-preserving involution
on two-counter machines in its own right.

## Executable instances

`mulMachine n` multiplies counter `a` by `n + 1` using counter `b` as its only scratch;
its first phase alone is the drain macro. `divModMachine n` divides by `n + 1`.
`branchMachine n` is the divisibility branch for `n + 1`. Each carries the corresponding
layout (`mulLayout`, `divModLayout`, `branchLayout`), so the general contracts apply to
it, and each is executable:
[`Examples`](../../../Silmaril/Computability/CounterMachine/Two/Macros/Examples.lean)
compares real runs against the proved cost formulas and configurations — `mulCost 3 4 0`
is 42 instructions and `(4, 0) ↦ (12, 0)`; `divModCost 3 14` is 19 and `14` splits as
`4 * 3 + 2` with the quotient in counter `b` and the remainder in the halting state;
`divisibleCost 3 12` is 26 and `indivisibleCost 3 14` is 38.

The examples also read one counter as `2 ^ x * 3 ^ y` and run the encoded operations on
it: dividing `12` by two leaves `6`, dividing it by three leaves `4`, multiplying `6` by
two returns `12`, and `9` — which has `x = 0` — comes back unchanged from the branch.

## What is not proved

This is one slice toward reducing an arbitrary counter count to two, and it stops well
short of that reduction:

- There is **no simulation of a `k`-counter machine by a two-counter machine**. The
  macros are fragment contracts; nothing here builds the composite machine, maps a
  `k`-counter machine's states into it, or proves a step-by-step correspondence. The
  Gödel-encoding reading in the examples is a reading of concrete runs, not a theorem
  about encoded configurations.
- Nothing about **universality or Turing-completeness** of two-counter machines is
  claimed or proved, here or in [`CounterMachine`](counter-machine.md).
- The encoding itself is not formalized: there is no `encode : (Fin k → Nat) → Nat`, no
  theorem that the primes are independent, and no statement that a two-counter machine's
  halting matches the encoded machine's.
- The costs are exact instruction counts for each fragment; they are not an asymptotic
  statement about a simulation's overhead.

What the slice does give is the arithmetic the reduction would need, with contracts
precise enough to compose: exact costs, exact exits, and a divisibility test that is
non-destructive on both branches.
