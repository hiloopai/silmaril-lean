# Private data space for resident Forth

[Device.Bytes.Defs](Bytes/Defs.lean) provides `Device.emit n` and
`Device.table`. Instantiate the emitted Core module once. Supply its
exports under the import name `device` to an
[engine](../README.md) built with those [word descriptors](../Words/README.md).
Only functions cross the module boundary.

| Forth word | Stack effect | Core export |
| --- | --- | --- |
| `@` | `( i -- value )` | `fetch(i32) → i32` |
| `!` | `( value i -- )` | `store(i32, i32) → ()` |

Addresses are **unsigned cell indices**. For example, `42 3 ! 3 @` leaves
42 on the stack when there are at least four cells. Each value keeps all
32 bits. Each instance starts at zero and owns a fixed memory32 of
⌈n / 16,384⌉ pages. Engines linked to the same instance share its writes.
Resetting an engine or reinstalling its function references does not
instantiate a fresh device.

An index at or above `n` causes a Wasm trap before any write. This applies
to the padding of the last page, negative signed indices, and indices such
as 2³⁰ that would wrap to byte zero if multiplied first. Earlier successful
writes survive. A client can catch the trap and make a new call. Engine
statuses such as stack underflow and unavailable word are separate from
this provider trap.

## What Lean proves

The [cell model](Spec.lean) updates a function from indices to values.
It has no Wasm operations. The [Core implementation](Defs.lean) checks
the index, scales it by four, and loads or stores a little-endian i32.
The proof connects them as follows.

* [Emission](Bytes/Thms.lean) succeeds exactly for 0 ≤ n ≤ 2³⁰. The bytes
  encode the module in the Core grammar and decode to the very same syntax.
  [Instantiation](Instance/Thms.lean) validates that syntax and identifies
  the unique ready instance and store, even when other modules are present.
* [Memory](Memory/Thms.lean) proves alignment, nonwrapping addresses,
  disjointness, initial contents and preservation of all other cells.
  The representation constrains only indices below the logical capacity.
* [Execution](Thms.lean) gives both directions of `finishes_iff` and rules
  out divergence for every arity-correct call in a live instance. There
  is no restriction on the numeric profile, host or other function bodies.
  The proof transfers paths of this closed, integer-only provider to the
  deterministic Core relation for uniqueness.
* `bytes_session_iff` characterizes the complete store and ordered replies
  from decoding, one instantiation and any finite list of named calls.
  `exact_calls` also gives a composable [session](../Session/Defs.lean)
  relation. Each transition, including a trap, restores `Live`.
* `call_iff` and `registered_iff` cover direct and indirect call sites.
  The latter requires an initialized table, an in-range slot and a matching
  type. `provider_preserves` discharges `Words.Preserves` for a caller
  importing this table whose memories exclude the device address.
  `Live.disjoint_fresh` proves separation for a freshly appended engine
  memory. A function signature alone does not establish isolation.

Core models fresh memory allocation as successful. A real runtime may
refuse to instantiate a large memory. The device has no growth, I/O,
concurrency or persistence across fresh instantiations.

## Examples and checks

[Tests](Tests.lean) trace symbolic values through two pages, failed
accesses, recovery and overwrite. The [sieve](../../../../../examples/wasm-demos/forth-engine/device/sieve.fth)
requires 20,001 cells. It clears the marks, strikes multiples starting
at each prime's square and returns 2,262. The program can be entered
again on the same instance. Its arithmetic stays below the signed i32
limit at this bound. The provider theorem does not prove the source
compiler or the sieve algorithm.

```sh
make check CHECK_TARGETS=+Silmaril.Wasm.Execution.ForthEngine.Device.Tests
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Device.Tests
```
