# Stage sequencing, and a Boolean-input unary reader

[The machine bridge](pds-machine-bridge.md) implemented the decoder's first stage over the
four-token alphabet and listed what came next: a way to **sequence** stages, and a stage
reading the **bits** a `UniformHaltingClock.Program` is actually started on. This topic
delivers both, and proves the bit stage produces the same decoder outcome as the token one.

[`Stage.Defs`](../../../Silmaril/Computability/Pds/Stage/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Stage/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Stage/Examples.lean)

## Sequencing, for any machine

```
def runSteps (M : Λ → TM2.Stmt Γ Λ σ) : Nat → TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)
def RunsTo (M) (k) (c c') : Prop := runSteps M k c = some c'

theorem RunsTo.trans (h₁ : RunsTo M k c c') (h₂ : RunsTo M m c' c'') : RunsTo M (k + m) c c''
theorem runSteps_halt (h : runSteps M k c = some c') (hh : Halted M c') :
    runSteps M (k + 1) c = none
```

`runSteps` counts **exact** label transitions of an arbitrary `Turing.TM2` program over
arbitrary finite stacks; `RunsTo.trans` is the reusable sequencing lemma — runs compose and
their counts add — and `runSteps_halt` makes an exact count exact (one transition past the
halt is unavailable). `runSteps_succ`, `runSteps_succ_right` and `RunsTo.one`/`refl` are the
small lemmas a stage proof needs.

The **frame** property that makes stages composable over *shared* stacks is carried by the
stage theorems themselves: every one is parameterized by the output stack's existing
contents and leaves them below what it writes.

## The Boolean-input stage

`bitReader : Turing.FinTM2` has `Γ k₀ = Bool`, so `Turing.initList bitReader bs` — the
configuration the `Program` wrapper starts a machine in, with `inputSymbol` the identity —
**is** the stage's entry configuration (`initList_eq`). Two labels, five states:

* `first` pops one bit (or rejects at the end of input) and remembers it;
* `second` pops its partner: `false false` (the token `u`) pushes a tick and returns to
  `first`; `false true` (the token `s`) accepts; a leading `true` (the tokens `l`, `r`)
  rejects; a missing partner — an **odd or truncated** tail — rejects.

This is the **fused** route: the bit pairs are consumed in place, so there is no adapter
stage, no scratch stack and no reversal, and the order of the input is preserved. What is
left on the input stack is the **encoded** suffix, ready for the next stage.

## What is proved

| | |
| --- | --- |
| `bitReader_unit` | one `u` pair: exactly **2** transitions, a tick pushed, back at the loop label — not halted, so it composes |
| `bitReader_ticks` | `n` ticks: exactly **2 n** transitions, run to the continuation; proved by iterating `bitReader_unit` through `RunsTo.trans` |
| `bitReader_success` | a terminated number: exactly **2 n + 2** transitions, `n` ticks on the output stack, the encoded remainder on the input stack |
| `bitReader_halts` | the machine halts and accepts **iff** the bit-level specification succeeds — terminated, truncated, odd and malformed input alike |
| `bitRunLength_le`, `bitReader_steps_le` | the linear bound: at most **\|bits\| + 2** transitions |
| `decNatBits_tokensBits` | the bit-level specification **is** [the encoded decoder](pds-encoded-input.md), through the coding: same number, remainder re-encoded |
| `bit_token_agree` | the bit stage and [the token stage](pds-machine-bridge.md) produce the **same** outcome — same ticks, corresponding remainder — at `2 n + 2` against `n + 1` transitions |
| `bitReader_success_initList` | the same, started from `Turing.initList` |

The sequencing lemma is load-bearing: `bitReader_ticks` is proved by composing `n` copies of
`bitReader_unit` with `RunsTo.trans`, and `bitReader_success` by composing the loop with the
terminator pair.

## No number-to-bits roundtrip is claimed

`Complexity.InputEncoding` turns a **number** into a word (`binary = Nat.bits`,
`unary = unaryEncodeNat`) and measures the word's length. `Nat.bits` is **not onto**
`List Bool` — a bit list with a trailing zero is not the `bits` of any number — so no
roundtrip between arbitrary bit lists and numbers is claimed here, and none is used: the
stage is initialized from a bit list, which is exactly what `Turing.initList` provides.
Turning a token string into the `word` of a number needs a sentinel or an explicit word
encoding with its own proof. [The representation bridge](pds-represent.md) now supplies one: a
final `true` sentinel, its round trip, and a finite-stack wrapper that strips it.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Stage/Examples.lean) runs the real
`Turing.TM2` step function in the kernel, from the `initList` configuration: the bits of
`u u s` accept in exactly **six** transitions with **two** ticks and an empty input stack,
and a seventh transition is unavailable; `u s l` stops at the terminator leaving the bits of
`l`; `[true, false]`, `[false]` (an odd tail) and `[]` are rejected in two, two and one
transitions. The sequencing lemma is exercised on a tally read in two chunks —
`2 · 2 + 2 · 3 = 10` transitions, five ticks, still at the loop label — and two more
transitions finish the number.

## What is still missing

In the order of [the machine bridge](pds-machine-bridge.md)'s list, with the first two items
now done for the number reader:

1. ~~sequencing~~ and ~~a Boolean-input stage~~ — this topic.
2. ~~**Machine-level composition of different machines**~~: done for stages sharing their
   stacks and state type by [the list stage](pds-list-stage.md)'s label lifting, whose run
   simulation is step for step. A stage with a *different* stack family or state type still
   needs an embedding of those.
3. **The rest of the decoder and the checker as machines**: the length-prefixed list loops
   are done for one field by [the list stage](pds-list-stage.md); the nested fields of the
   grammar, the work lists, the validator's scans and rebuilds and the solver core are
   not.
4. ~~**The number-to-word adapter**~~: [the representation bridge](pds-represent.md).
5. **Fuel arithmetic, allocation and simulation overhead**: still uncharged and
   unimplemented.
6. **A charged clock**: `Complexity.EXPTIME` is `HasTimeDecider .exponential`, which needs a
   `Program` and a `PolynomialClock` bounding its steps on every input.

**No complexity-class claim.** Two verified stages and a sequencing lemma are not a decider.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
