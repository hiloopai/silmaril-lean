# The machine bridge: a checked stack machine for the checker's first stage

[The charged cost model](pds-charged-cost.md) and
[the encoded checker](pds-encoded-checker.md) charge the checker in a list-cell model and
state, repeatedly, the same missing piece: **nothing relates a charge to an actual machine**.
This topic starts that bridge with a real one — a `Turing.FinTM2`, the model
[`UniformHaltingClock.Program`](../../../Silmaril/Computability/UniformHaltingClock/Defs.lean)
is built on and the one `Complexity.EXPTIME` ultimately quantifies over — implementing the
decoder's first stage and proved against it.

[`Machine.Defs`](../../../Silmaril/Computability/Pds/Machine/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Machine/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Machine/Examples.lean)

## The machine

Two stacks, the four input tokens as the input alphabet, **one label**, and the popped symbol
as the only state:

```
K = {inp, out},  Γ inp = Tok,  Γ out = Unit,  Λ = {scan},  σ = Option Tok
m scan = pop inp (fun _ v => v)
           (branch (· == some u)
             (push out (fun _ => ()) (goto fun _ => scan))
             halt)
```

`natReader : Turing.FinTM2` bundles it with the finiteness the model demands (`Fintype` for
the stack index, the labels, the states and the input alphabet). One label transition
consumes one token; a tick is pushed per `Tok.u`, so **the output stack is the number in
unary**; the machine halts as soon as it pops anything else.

## What is proved

```
theorem natReader_success (ts) (n) (rest) (acc) (h : decNat ts = some (n, rest)) :
    stepsN (n + 1) (config ts acc)
      = some (haltCfg (some Tok.s) rest (List.replicate n () ++ acc))
```

— exactly `n + 1` label transitions; the number in unary on the output stack above whatever
was already there; `Tok.s` in the state, which is the accept condition; and the
**unconsumed suffix on the input stack**, which is what makes the stage composable. The
statement is against [the encoded topic's](pds-encoded-input.md) `decNat`, so the machine is
checked against the decoder the charged model uses, not against a restatement of itself.

```
theorem natReader_steps_le (ts) (acc) :
    ∃ k c, k ≤ ts.length + 1 ∧ stepsN k (config ts acc) = some c ∧ halted c = true ∧
      (accepted c = true ↔ (decNat ts).isSome = true)
```

— the **numerical transition bound**, on valid *and* malformed input: a terminated number, a
run of ticks that falls off the end, a wrong tag, the empty string. `runLength` is the exact
count (the leading ticks plus the token that stops the machine), and
`natReader_success_steps` records `n + 1 ≤ |input| + 1` for the terminated case.

`step_u`, `step_halt` and `step_nil` pin one transition each; they are what a composition
consumes, and they are stated from an arbitrary incoming state (`cfgAt v …`) because a
composed stage hands one over.

## Conventions, kept apart

* **`stepsN` counts exact label transitions** of `Turing.TM2.step`. It is deliberately not
  `Turing.TM2OutputsInTime`: that predicate's `Turing.haltList` convention demands the output
  on `k₁` with **every other stack empty** and `σ` back at its initial value, and a
  composable stage must leave its remainder on the input stack. The two conventions cannot
  both describe this machine, and the standalone one is the one a pipeline needs.
* **The `Program` initializer is a different thing again.**
  `UniformHaltingClock.Program` requires `Bool ≃ Γ k₀` and starts from
  `Turing.initList tm ((encoding.word n).map inputSymbol)` — the **binary word of a natural
  number** on the input stack. This machine's input alphabet is the four-token one, so a
  `Program`-level composition needs the tokens as bits: `tokensBits` is the fixed coding
  (two bits per token) with `bitsToken_tokenBits` its roundtrip and `length_tokensBits` its
  length bound, so a bound polynomial in tokens is polynomial in bits.

## What this is not

A single verified stage with a step bound is **not a decider**, and this topic claims no
complexity-class membership. Explicitly still missing, in order:

1. ~~The bit-pair decoding stage.~~ Done, as a **fused** reader that consumes bit pairs in
   place: [the bit stage](pds-bit-stage.md), whose input alphabet is `Bool` and which is
   started by `Turing.initList` itself. It is proved to produce the same decoder outcome as
   this machine.
2. **The `Nat` adapter**: `InputEncoding.word` is `Nat.bits` (or unary) of a *number*, so a
   `Program` over a token language also needs the number-to-bit-string convention tied to the
   token string. Not proved here.
3. **Machine-level composition.** The exact-step sequencing lemma for runs of one program is
   done ([the bit stage](pds-bit-stage.md)'s `RunsTo.trans`); combining two *separately
   written* machines over a disjoint label space still needs a relabelling lemma, and is not
   built.
4. **The rest of the decoder and the checker as machines**: the length-prefixed list loops,
   the work lists, the validator's scans and rebuilds, and the solver core.
5. **Fuel arithmetic, allocation and simulation overhead**: the charged model's fuel
   (`Solver.fixFuel`, which multiplies `2 ^ |states|`) is uncharged and unimplemented; so is
   every list cell's allocation, and so is the overhead of simulating list operations on
   stacks. [The encoded checker](pds-encoded-checker.md) lists these as uncharged, and a
   machine implementation would have to pay for them.
6. **A charged clock**: `Complexity.EXPTIME` is `HasTimeDecider .exponential`, which needs a
   `Program` *and* a `PolynomialClock` bounding its steps on every input. One stage's bound
   is not that.

**No `Complexity.EXPTIME` membership is claimed**, and none follows from a verified first
stage.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Machine/Examples.lean) runs the actual
`Turing.TM2` step function in the kernel: `u u s` halts after exactly **three** transitions
with `Tok.s` in the state, **two** ticks on the output stack and an empty input stack, and a
fourth transition is unavailable; `u s l r` stops at the terminator and leaves `l r` on the
input stack; a wrong tag stops in one transition unaccepted; `u u u` runs off the end
unaccepted; the empty string is unaccepted — and in each case `decNat` agrees. The coding's
roundtrip and length are computed too.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched, as in the previous slices.
