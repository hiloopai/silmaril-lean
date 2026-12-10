# Raw bit lists as numbers: the representation bridge to `EXPTIME`

[`Complexity.EXPTIME encoding L`](../../../Silmaril/Computability/Complexity/Defs.lean) is
`HasTimeDecider .exponential encoding L`, a statement about a language of **natural numbers**.
A `UniformHaltingClock.Program` is started on `Turing.initList` of `encoding.word n`, and for
`.binary` that word is `Nat.bits n`. `Nat.bits` is least significant bit first and is not onto
`List Bool`: no word ends in `false`, and `[]` belongs to `0`. The PDS machines are written
against arbitrary raw bit lists. This topic connects the two with an actual finite-stack
wrapper and proves the whole adapter, including its transition overhead.

[`Represent.Defs`](../../../Silmaril/Computability/Pds/Represent/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Represent/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Represent/Examples.lean) ·
[`RawClass.Defs`](../../../Silmaril/Computability/Pds/RawClass/Defs.lean) ·
[`RawClass.Thms`](../../../Silmaril/Computability/Pds/RawClass/Thms.lean)

## The representation

`encodeBits bs` is the number whose `Nat.bits` is `bs ++ [true]`, a final `true` sentinel at the
most significant end. `decodeBits n` is `none` at `0` and `n.bits.dropLast` otherwise.

| theorem | statement |
| --- | --- |
| `bits_encodeBits` | `(encodeBits bs).bits = bs ++ [true]`, the real `Nat.bits` order |
| `decodeBits_encodeBits`, `encodeBits_injective` | lossless round trip |
| `decodeBits_eq_some_iff` | `decodeBits n = some bs ↔ encodeBits bs = n` |
| `decodeBits_eq_none_iff` | `decodeBits n = none ↔ n = 0`: `0` is the only number outside the image |
| `binary_size_encodeBits` | `InputEncoding.binary.size (encodeBits bs) = bs.length + 1` |
| `length_of_decodeBits` | a decoded list is one bit shorter than its binary input |
| `natLanguage_encodeBits` | `natLanguage L (encodeBits bs) ↔ L bs`, an exact iff |
| `not_natLanguage_zero` | `0` is in no represented language |

`natLanguage L n` is `∃ bs, encodeBits bs = n ∧ L bs`.

## The interface a raw machine must meet

```lean
def RawReturns (p : Program) (bs : List Bool) (result : Bool) (steps : Nat) : Prop :=
  ∃ final, p.Path steps (Turing.initList p.tm (bs.map p.inputSymbol)) final ∧
    p.tm.step final = none ∧ p.answer final.var = result

def HasRawTimeDecider (kind : ClockKind) (L : List Bool → Prop) : Prop :=
  ∃ program clock, ∀ bs, ∃ result steps,
    RawReturns program bs result steps ∧ steps ≤ kind.budget clock bs.length ∧
    (result = true ↔ L bs)
```

This is `HasTimeDecider` with the number replaced by the raw list: one fixed finite TM2
program, started on the raw bits, halting on every raw list with the exact answer within a
clock of the raw length. It is the whole remaining machine and answer contract for a raw solver.

## The wrapper

`wrap p` is `Initialization.Setup.program` for a three-phase setup `stripSetup p`, with one
scratch stack over the input alphabet and memory `Option Γ₀ × Bool` (last popped symbol and an
armed flag). The phases are actual TM2 statements:

| phase | statement | cost on `bs ++ [true]`, `m = |bs|` |
| --- | --- | --- |
| `down` | pop the input, push it on scratch; on empty input go to `drop` | `m + 2` |
| `drop` | pop the scratch top, which is the sentinel, and go to `up`; on empty scratch **halt** | `1` |
| `up` | pop scratch, push it back on the input; on empty scratch arm the answer and jump to `p.main` | `m + 1` |

The answer is `armed && p.answer`. The body's statements are lifted by
`Setup.liftStmt`, whose step simulation `Setup.step_embed` was already proved. So:

```lean
theorem wrap_returns (h : RawReturns p bs result steps) :
    (wrap p).Returns .binary (encodeBits bs) result (stripCost bs.length + steps)
theorem wrap_returns_zero (p : Program) : (wrap p).Returns .binary 0 false 2
```

`stripCost m = 2 m + 4`, and it is exact. At the handover the configuration is the body's own
`Turing.initList p.tm (bs.map p.inputSymbol)`, embedded with the scratch stack empty. On `0`
the input is empty, `drop` finds the scratch stack empty and halts unarmed, so the answer is
`false` whatever `p.answer` returns on the initial state.

## The class transfer

```lean
theorem hasTimeDecider_natLanguage (h : HasRawTimeDecider kind L) :
    HasTimeDecider kind .binary (natLanguage L)
theorem exptime_natLanguage (h : HasRawTimeDecider .exponential L) :
    Complexity.EXPTIME .binary (natLanguage L)
theorem p_natLanguage (h : HasRawTimeDecider .polynomial L) : Complexity.P .binary (natLanguage L)
```

The clock is `ClockKind.overhead_bound` with overhead `2 (x + 1)`. On `encodeBits bs` the size
is `m + 1` and `2 m + 4 + steps ≤ 2 ((m + 1) + budget (m + 1) + 1)`, using that both clock
kinds are monotone (`budget_mono`). On `0`, `2 ≤ 2 (budget 0 + 1)`.

## The PDS raw language, conditionally

`RawClass.rawReach bs` is `∃ q, Raw.rawQuery bs = some q ∧ Checker.valid q ∧ q.system.Reaches
(configSet q.automaton) (queryConfig q)`.

| theorem | statement |
| --- | --- |
| `rawReach_iff_checker` | `rawReach bs ↔ ∃ ts, bitsToken bs = some ts ∧ Checker.decideEncodedReach ts = true` |
| `rawReach_encQuery` | on `tokensBits (encQuery q)`: validity and reachability |
| `natLanguage_rawReach_encQuery` | the same for the number `encodeBits (tokensBits (encQuery q))` |
| `exptime_rawReach_of` | `Task.rawSolver → Complexity.EXPTIME .binary (natLanguage rawReach)` |

`Task.rawSolver` is `HasRawTimeDecider .exponential rawReach`, which is the future raw solver's
execution and running-time theorem. **It is not proved.** The parser and packer handle the first
two fields, and the saturation machine starts from a prepared frame, but no finite-stack program
runs the whole raw solver yet. No unconditional membership and no hardness is claimed for
`rawReach`.

## An unconditional instance

`RawClass.bitProgram` packages the Boolean-input unary reader
[`Stage.bitReader`](pds-bit-stage.md) as a `Program`. `bitProgram_decides` gives
`HasRawTimeDecider` for `unaryHead` ("the bits begin with a terminated unary number") with at
most `|bs| + 2` transitions, so `p_unaryHead` and `exptime_unaryHead` hold without hypotheses.
These results show that the interface can be met and that the bridge produces real class
statements. They say nothing about PDS reachability.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Represent/Examples.lean) evaluates the coding
(`encodeBits [false, true] = 6`, with trailing `false` bits kept distinct, and `decodeBits 0 = none`).
It also runs the wrapped unary reader with the real `TM2.step` in the kernel:

| input | result |
| --- | --- |
| `u u s`, 6 raw bits | still running at 21, halted accepting at **22** = `stripCost 6 + 6`, no 23rd transition |
| `true true` | halted rejecting at 10 = 8 + 2 |
| `[]` (the number `1`) | halted rejecting at 5 = 4 + 1 |
| the number `0` | halted rejecting at **2**, no third transition |

## Not claimed

Nothing here runs the raw PDS solver, and the raw parser, packer and saturation modules are
unchanged. The bridge uses the generic `Initialization.Setup` lifting, not `Wire`, because it
must also extend the finite state; `Wire` extends stacks only.
