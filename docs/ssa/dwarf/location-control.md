# Bounded DWARF expressions for optimized locals

Import [Control.Defs](../../../Silmaril/Dwarf/Location/Control/Defs.lean)
for execution and [Control.Thms](../../../Silmaril/Dwarf/Location/Control/Thms.lean)
for proofs. The namespace is `Silmaril.Dwarf.Location.Control`. This
standalone evaluator reuses the [Location](location.md) machine, CU context,
integer operations and local observer.

The [piecewise evaluator](location-pieces.md) composes these programs
with typed suffixes and other fragments of the same local.

## Check a local

1. Select one simple expression for the intended object, frame, PC and view.
   Call `Control.readProgram ctx block` with its bounded Wire cursor or
   `Control.decode ctx bytes` with its bytes. Both return a reusable
   `Checked` program or an error. Supply a little-endian CU context.
2. Obtain a machine snapshot `m`, optional independently verified frame
   base `fb` and `Expected` value from the compiler or execution model.
   Include a physical layout to distinguish matching bits in the wrong place.
3. Use `Control.check p m fb fuel expected`. Only `.ok true` verifies
   the claim. A disagreement is `.ok false`. Underflow, missing inputs
   and exhaustion are errors. To inspect the result before an object read,
   use `Control.eval p m fb fuel`. A recovered address or value belongs
   to this snapshot. Re-evaluate the program whenever the state changes.

For example, GCC can describe the maximum of two parameters by copying
their register values, comparing them, branching over a swap and dropping
the smaller value. The last `DW_OP_stack_value` makes the surviving word
the local's value. Without that operation the final word names memory.
No access rights follow from a computed address.

## What the proofs establish

* `readProgram_spec` relates the recorded target width, block length and
  instruction sequence to successive single-opcode reads. `Program.Valid`
  requires positive, contiguous instruction spans tiling the whole block.
  `fetch_iff`, `target_spec` and `no_operand_target` identify the
  instruction at an offset and exclude jumps into any operand. Validation
  checks even unreachable jumps. For hand-built IR, `Program.validate`
  checks structural constraints only. It cannot certify a wire encoding.
* `Step` specifies instruction membership and stack effects. Taken jumps
  satisfy signed byte-position equality. `Execution` describes termination
  in an exact number of steps without mentioning interpreter fuel.
  `arithmetic_iff`, `step_iff` and `run_iff` relate these rules to execution.
  The rules reuse Location's primitive reads and ordinary binary operators.
  `stack_bound` bounds final stack growth by the number of executed steps.
* `eval_iff` requires matching width, a terminating execution from an empty
  stack and a top word. `eval_more_fuel` preserves successes.
  `check_iff` characterizes acceptance by `TrueWithin`, which requires
  that execution and a matching independent `LocalTrue` observation.
  Exhaustion alone says nothing about termination with a larger budget.

## Specification and limits

See [DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) and
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.5, 2.6 and 7.7.
The [errata inventory](errata.md) records the public artifact hashes.
The operation names below omit the `DW_OP_` prefix.

| Section | Accepted operations |
| --- | --- |
| §§2.5.1.1–2 | `addr`, `lit0..31`, `const{1,2,4,8}{u,s}`, `constu`, `consts`, `breg0..31`, `bregx`, `fbreg` |
| §2.5.1.3 | `dup`, `drop`, `over`, `pick`, `swap`, `rot`, `deref`, `deref_size`, `call_frame_cfa` |
| §2.5.1.4 | `abs`, `and`, `div`, `minus`, `mod`, `mul`, `neg`, `not`, `or`, `plus`, `plus_uconst`, `shl`, `shr`, `shra`, `xor` |
| §2.5.1.5 | `eq`, `ne`, `ge`, `gt`, `le`, `lt`, `bra`, `skip` |
| Special operations and §2.6 | `nop`, terminal `stack_value` |
| v5 only | `addrx`, `constx` and single-register `entry_value` using the independent entry snapshot, as in issue 230808.1 |

The target is flat and uses 1, 2, 4 or 8 address bytes. The stack holds
generic address-sized bit patterns. Signed division truncates toward zero.
Arithmetic right shift extends the sign bit, equivalent to floor division
by the corresponding power of two. For example, shifting −7 right by one
gives −4 and dividing −7 by two gives −3. Generic modulo uses unsigned
operands. Zero divisors, oversized shifts, negation or absolute value of
the signed minimum and division of that minimum by −1 fail explicitly.

The block limit is 1024 bytes. Branches use a signed little-endian 16-bit
displacement from the byte after the operand. The profile permits the
exact end as an exit. A branch condition is popped on both paths. Every
executed instruction costs one step, including `stack_value`. The exit
itself costs none. Additional words below the result are discarded.
Unknown opcodes and unavailable CU references fail during disassembly,
even in dead code. Machine reads are eager only on the executed path.
An empty block returns `emptyDescription`, indicating unavailability.

This API takes an already selected expression. It leaves the original
Location list and tree readers, call-frame interpreter and shared exports
unchanged. Use the tree profile for register locations, composite pieces,
implicit byte blocks and typed operations. Combining those features with
branches, procedure calls, TLS, alternate address spaces, split units and
vendor extensions remains unsupported. In particular the inter-module
call correction in issue 230120.1 is outside this profile. No proof here
identifies the correct DIE or list row, validates scope, guarantees
termination, or establishes compiler correctness for all reachable states.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Location.Control.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Location.Control.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true tests/dwarf/ControlAxioms.lean
lake env python3 -B tests/dwarf/control_compilers.py
node tests/ssa/krishnaswami/check_docs.cjs
```

The [Lean tests](../../../Silmaril/Dwarf/Location/Control/Tests.lean)
include kernel-checked scalar and branch examples, plus executable
regressions for loops, signed displacements, malformed dead code,
eager faults and a frame-relative spill.

The [live test](../../../tests/dwarf/control_compilers.py) requires Linux
x86-64, GCC, Clang, GNU binutils, GDB with permission to debug its child,
Python 3 and [pyelftools](https://github.com/eliben/pyelftools).
It extracts the selected expressions from linked executables at the
`calc` symbol. GDB reads all general-purpose registers from stripped
copies. The [client](../../../tests/dwarf/ControlCompiler.lean) checks
each location against source arithmetic and rejects a changed bit.
For GCC it requires both edges of identical maximum-expression bytecode.
Compiler output can vary. The fixture requires named locals with specific
opcodes and, for a list, a single bounded row. These finite observations
and external tools are independent regression evidence.
