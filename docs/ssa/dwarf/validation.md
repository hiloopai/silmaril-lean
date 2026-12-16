# Checking a local and its caller together

Use [Validation.Defs](../../../Silmaril/Dwarf/Validation/Defs.lean)
for execution or [Validation.Thms](../../../Silmaril/Dwarf/Validation/Thms.lean)
for the public contract. The namespace is `Silmaril.Dwarf.Validation`.
This is a composition of resolved DWARF 4/5
[bindings](bindings.md), [locations](location.md) and [frame rules](frame.md).
See the [feature map](features.md) for the corresponding sections.

## Inputs

1. Populate `Debug` with the complete binding slice, the location plan
   for each concrete DIE and compiled unwind rows for this address space.
2. Supply a little-endian 32- or 64-bit machine snapshot, including its
   PC, CFA, observed bytes and registers. Both checks use the same
   registers. The unwind adapter obtains words by loading these bytes.
3. Build `Expected` independently at the same instruction and dynamic
   activation. Supply the logical inline stack, entity, kind, width and
   value from IR execution, the expected frame base and the caller
   snapshot. Optionally include a physical allocation layout.
4. Run `check debug width machine key expected`. Only `.ok ()` confirms
   agreement. Missing plans, failed recovery, identity mismatch and
   value disagreement produce errors.

## Contract

`check_iff` characterizes success by `Correct`. The target widths
match. The unwind row is unique and recovers the supplied CFA, return
address and requested registers. The CFA used in location expressions
agrees with the independently supplied caller CFA. Exactly one binding
matches and every enclosing scope is active. All applicable copies and
frame descriptions agree with the requested observation.

For a local-only check with an independently justified frame base,
use `Bindings.validateLocal` and pass `debug.storage`. The theorem
`check_local` proves that joint success implies success of that check
with this frame base, including every applicable local copy.

This profile requires a CFA and rejects unwind expression blocks.
The caller must establish faithful decoding and normalization, valid
object identities, synchronization with the source activation, and
independence and completeness of the supplied evidence. One successful
snapshot says nothing about untested states.

## Check

The [client](../../../Silmaril/Dwarf/Validation/Tests.lean) compares
the assignment `x = arg + 3` with a byte spilled below the CFA.
The saved return address occupies another word in the same memory.
It changes the source input, PC, CFA, available memory and location
plan separately and checks the resulting errors by kernel reduction.

```sh
lake build --wfail +Silmaril.Dwarf.Validation.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Validation.Tests
```
