# Forth interpreter variants

The [batch compiler](../Concrete/Defs.lean) resolves redefinitions, private
branch blocks and recursive calls to natural-number addresses. The
[variant program format](Defs.lean) keeps the entry point and finite
dictionary as data. `Program.map` changes only literal cells and primitive
indices. Missing names, first-binding shadowing, empty bodies and recursive
references survive translation.

## Integer and machine arithmetic

Use `Concrete.interpret` for unbounded integers. `Variants.Signed.interpret`
takes a width in bits and displays signed two's-complement results.
Both use the same reader, input order (top first) and budget, including
one step for the final halt.

```lean
module
meta import Silmaril.Calculi.Forth.Variants.Defs

open Silmaril.Calculi.Forth

#guard Concrete.interpret ": square dup * ; 12 square" 6 = .ok [144]
#guard Variants.Signed.interpret 8 ": square dup * ; 12 square" 6 = .ok [-112]
#guard Variants.Signed.interpret 8 "7 256 /" 3 = .fault .invalidOperand
```

Input, literals and arithmetic results wrap modulo 2^w. Division truncates
towards zero. MIN / -1 wraps, and the zero-divisor check uses the wrapped
operand. Comparisons return all ones or zero. Width zero is the degenerate
one-cell-value model. Use 32 or 64 for the corresponding signed profiles.
The stack and dictionary have no imposed size limits.

## What commutes

[Thms](Thms.lean) is optional. The runtime has no category or lattice imports.

- `Signed.modular` uses the integer primitives and reduces operands only at
  signed comparisons, division and flag tests. `Signed.reduction` is a strict
  [presentation arrow](../Maps/Thms.lean) from this independent specification
  to the bit-vector machine. It commutes on arbitrary states and saved frames.
- `run_modular` gives equality at **each** budget, including precise faults
  and timeout. `eval_modular_iff` gives preservation and reflection of finite
  evaluation up to the terminal cell map. `approx_modular` compares the
  [resource lattice](../Implementations/Thms.lean) approximations, which
  forget both faults and timeout.
- `run_of_safe` compares with ordinary integer Forth. The executable
  `Signed.safe` checks just the path taken within the budget. It requires
  unchanged operands at division and comparisons and unchanged truth values
  at branches. This sufficient test allows overflow in addition, subtraction
  and multiplication. The final cells still agree only modulo 2^w.

For instance, the flag 256 selects the true branch over integers and the
false branch at width 8. A final result in range does not rule out such
an earlier change in control flow. [Examples](Examples.lean) exercise
both branches, recursion, wraparound, faults and exhaustion.

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.Forth.Variants.Examples
```

## Buffered memory and I/O

[Device](Device/Defs.lean) adds four native definitions to integer Forth.
Heap addresses are cell indices. The client supplies an array of integers,
a byte input list and an output buffer. All three are ordinary data.
Execution performs no host I/O.

| Name | Action |
| --- | --- |
| `@` | Replace the address on top with the cell at that address. |
| `!` | Pop the address and then the value. Replace the addressed cell. |
| `key` | Read one byte and push its unsigned integer value. |
| `emit` | Pop an integer in the range 0 through 255 and append one byte. |

```lean
module
meta import Silmaril.Calculi.Forth.Variants.Device.Defs

open Silmaril.Calculi.Forth.Variants

#guard match Device.interpret "key 0 ! 0 @ emit" 20 ⟨[], {heap := #[0], input := [65]}⟩ with
  | .ok (.inl (.ok st)) => st.world.heap == #[65] && st.world.output == #[65]
  | _ => false
```

Short stacks fault with `underflow`. Negative or out-of-bounds addresses,
end of input and invalid output bytes fault with `invalidOperand`.
[A rejected primitive](Device/Thms.lean) keeps its input store. Earlier
writes and I/O remain visible. No automatic heap growth, blocking,
transaction rollback or Unicode conversion is implied.

`Device.parseWith` takes an ordered vocabulary of names and opcodes.
The first matching entry wins. The batch compiler starts after these
addresses. The native words are dictionary calls with ordinary return
costs. User definitions can shadow them. Use single-token names that
do not conflict with compiler delimiters. Names can shadow core words
and numeric tokens. An empty vocabulary gives precisely the original
compiler followed by `Device.lift`. Adding bindings can change resolution.

## Indexed execution

[Indexed.compile](Indexed/Defs.lean) builds a reusable sparse dictionary of
array blocks. `Image.runM` takes a flag test and a primitive handler.
A call saves a block and the next program counter. A branch enters a
one-call block, just as in the [open machine](../Effects/README.md).
`Image.runPure` accepts the original machine's primitive and test functions.
`Device.runIndexed` is a convenience entry point for a single device run.

[The correspondence proofs](Indexed/Thms.lean) apply to any lawful monad.
`runM_view` maps suspended cursors to unexecuted suffixes and leaves
terminal replies unchanged. The only dictionary requirement is equality
after reading back each block, proved for `compile` even on duplicate
or sparse keys. `runM_add` permits resumption on the same image with
no repeated effects. `within_iff` compares possible results against
independent operational rules when the monad has an exact support model.
`exec_iff` characterizes deterministic finite execution. The pure
specializations cover both integer and signed programs at the same fuel.

[Indexed.Resources](Indexed/Resources.lean) places deterministic executions
in the existing implementation lattice. This specification counts faults
with final stores as answers. Only suspension is a refusal. Approximations
increase with fuel and have the full finite specification as least upper
bound. This gives no uniform termination bound or speed guarantee.

[Device examples](Device/Examples.lean) compare intermediate states,
exercise recursion and resume a suspended input operation.

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.Forth.Variants.Device.Examples
```

See the [Forth project](../../../../docs/projects/forth/README.md) for the
other semantics and translations.

## Changing interpreters

[Maps.Defs](Maps/Defs.lean) bundles a Forth alphabet, world type, control
rules and monadic handler as `Dialect m`. A map between two dialects
changes names, opcodes, cells and worlds. It must preserve lookup,
including misses, and flag tests. At the mapped request, the new handler
must equal the old effect with its reply mapped. Mapping a reply includes
the store on either exit.

- [Maps.Thms](Maps/Thms.lean) gives identity, composition, the alphabet
  functor and a lift of the original presentation category. `stepM_map`
  and `runM_map` commute in any lawful monad. With a support model,
  `within_map_iff` and `exec_map_iff` give exact preimages for independent
  operational observations at translated initial states.
- [Maps.Profiles](Maps/Profiles.lean) includes compiled integer programs
  in the device dialect. `Device.lift_conservative` identifies the original
  result and proves the device unchanged, even on exhaustion or failure.
  `Dialect.ofPresentation (Signed.reduction w p) g` transports signed
  arithmetic with any change `g` of inert worlds.
- [Instrument](Instrument.lean) wraps any handler with a private counter,
  log or other accumulator. It records each reply, even a fault. The
  `eraseRecord` arrow proves that forgetting the accumulator commutes with
  execution. Local control steps and blocked requests produce no record.
- [Maps.Integer](Maps/Integer.lean) gives concrete models of the
  [Forth institution](../Institution/README.md). Every bit vector has an
  integer representative. The complete input/output behavior of
  `Signed.model` is therefore the direct image of `Signed.modularModel`.
  Equations and refinements descend. They reflect if we compare the
  *images* of the integer observations. Without that qualification,
  even literal equality fails to reflect. For example, 0 and 256 define
  equal programs at width 8 and distinct ones over integers.

[Examples](Maps/Examples.lean) check this counterexample, a log across a
fault and the composition of meter erasure with device inclusion.

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.Forth.Variants.Maps.Examples
```

## Program semantics and institutions

Use these optional headers for unbounded programs and comparisons between
implementations. They use the [shared denotation](../Denotation/README.md)
and [Forth institutions](../Institution/README.md).

| Header under `Variants.Semantics` | Entry points |
| --- | --- |
| [Elgot](Semantics/Elgot.lean) | `Dialect.denote_map`, `code_map`, `fold_tree_map`, `Indexed.iter_view`, `tree_view` |
| [Defs](Semantics/Defs.lean), [Thms](Semantics/Thms.lean) | `Dialect.indexedInstitution`, `toFinite`, `compiled_iff`, `sat_retarget_iff` |
| [Powerset](Semantics/Powerset.lean) | `Dialect.powersetIso` |
| [Kleisli](Semantics/Kleisli.lean) | `Dialect.transformation`, `mem_iff_returns`, `eq_iff_rel`, `le_iff_rel` |
| [Profiles](Semantics/Profiles.lean) | `Dialect.embed`, `Device.model`, `mem_approx`, `inclusion_sat_iff` |

For a lawful complete Elgot monad, a dialect arrow gives a natural
transformation from the source program semantics to the target semantics
after renaming. Its component maps a reply, including the store of an
existing fault. Iteration transfer changes both the returned reply and
the state of the loop. When only code storage changes, uniformity
identifies the open weak trees because the event and reply types stay
fixed. Blocking and divergence then agree for every primitive relation.
For different event languages the comparison is **after folding** into
the common monad. General iteration need not choose a least solution.

For a monad with exact support, `Dialect.indexed` observes inputs and
terminal replies of the array interpreter over all finite budgets.
`toFinite` is an institution morphism to the independent operational
institution. It leaves alphabets and sentences alone and interprets the
handler by its support relation. With the powerset monad, reifying
arbitrary sets of replies is an inverse, giving an isomorphism in
`Silmaril.Logic.Institution.Ins`. This is a mathematical representation
of possible replies. It requires no algorithm for enumerating them.

Finite observations alone do not distinguish a blocked computation
from one with only infinite paths. A fixed budget is also insufficient
to decide a sentence, which compares behavior on **all** inputs.
Transporting those sentences between concrete dialects requires a
source representative for every target input. Injectivity on complete
input/output observations suffices for reflection. For the device
inclusion both conditions hold. For a private log, erasure covers all
inputs once an initial log exists, but may identify different outputs.

[Examples](Semantics/Examples.lean) instantiate the natural transformation
on signed cells and use independent transition witnesses for a device
fault and an infinitely branching primitive with both successes and a fault.

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.Forth.Variants.Semantics.Examples
```
