# Machine control for length-prefixed fields

[The bit stage](pds-bit-stage.md) gave an exact-step sequencing lemma for runs of **one**
program and a single number reader, and named machine-level composition and the decoder's
list loops as what came next. This topic builds both: the reusable **label-lifting**
construction that embeds a separately written stage into a larger machine with a run
simulation, and a real `Turing.FinTM2` with **control flow** — a counted loop over a work
stack, reading a length-prefixed field of [the encoded grammar](pds-encoded-checker.md).

[`ListStage.Defs`](../../Silmaril/Computability/Pds/ListStage/Defs.lean) ·
[`Thms`](../../Silmaril/Computability/Pds/ListStage/Thms.lean) ·
[`Examples`](../../Silmaril/Computability/Pds/ListStage/Examples.lean)

## Label lifting, with a run simulation

```
def Stmt.relabel (f : Λ → Λ') : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ' σ
def Cfg.mapLabel (f : Λ → Λ') (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ' σ
def Extends (M : Λ → TM2.Stmt Γ Λ σ) (M' : Λ' → TM2.Stmt Γ Λ' σ) (f : Λ → Λ') : Prop :=
  ∀ l, M' (f l) = Stmt.relabel f (M l)

theorem runSteps_relabel (hM : Extends M M' f) (k) (c) :
    runSteps M' k (Cfg.mapLabel f c) = (runSteps M k c).map (Cfg.mapLabel f)
theorem RunsTo_relabel (hM : Extends M M' f) (h : RunsTo M k c c') :
    RunsTo M' k (Cfg.mapLabel f c) (Cfg.mapLabel f c')
```

`Extends M M' f` is the obligation a composite machine discharges **by construction** — on
a disjoint union of label types it is `rfl` — and the simulation says a lifted run is a run
of the big program **step for step**: no overhead, same stacks, same counts. Composed with
[`RunsTo.trans`](pds-bit-stage.md), that is the interface for writing and verifying the
decoder one field at a time and then chaining the fields.

This is item 2 of [the machine bridge](pds-machine-bridge.md)'s list, for stages that share
their stacks and state type; nothing here merges differing stack families.

## The list-field machine

`listReader : Turing.FinTM2` has `Γ k₀ = Bool`, so `Turing.initList` starts it directly
(`initList_eq`). Three stacks, five labels, six states:

```
Γ inp = Bool    the input, as the two-bits-per-token coding
Γ out = OutSym  the framed output: one tick per unit, one separator per element
Γ cnt = Unit    the work stack: one tick per element still to read
```

* `len1`/`len2` read the unary **length** prefix, pushing one `cnt` tick per unit, and go to
  `loop` at the terminator;
* `loop` pops one `cnt` tick: none left means **accept**, one popped means read an element;
* `el1`/`el2` read one element's unary number, pushing one `out` tick per unit, and at the
  terminator push a **separator** and return to `loop`.

`numFirst` and `numSecond` are **shared statement builders**: `numSecond` takes the stack to
tick, the symbol to push, the label to loop back to, and the statement to run at the
terminator — a continuation. The same construction therefore serves the length prefix
(ticking `cnt`, continuing to `loop`) and the elements (ticking `out`, writing a separator);
its transition lemmas are proved once, against the hypothesis
`listProgram L = numFirst next`, and instantiated at both labels.

The output is **serialized** on a finite alphabet: `framed ms` is the specification of the
output stack, top first, so a list `[m₁, …, mₖ]` leaves
`framed [m₁, …, mₖ] = framed [m₂, …, mₖ] ++ (sep :: replicate m₁ tick)` above whatever was
there before. No stack of stacks, no unbounded alphabet.

## What is proved

| | |
| --- | --- |
| `step_relabel`, `runSteps_relabel`, `RunsTo_relabel` | an embedded stage runs step for step in the larger machine |
| `step_numFirst_cons`/`_nil`, `step_numSecond_unit_cnt`/`_term_cnt`/`_unit_out`/`_term_out` | the shared builders' transitions, proved once and instantiated at both fields |
| `step_numSecond_nil_cnt`/`_bad_cnt`/`_nil_out`/`_bad_out` | **rejection**: a missing partner bit, and a first bit that is not `false` |
| `step_loop_cons`, `step_loop_nil` | the counted loop: one tick popped dispatches an element, no ticks left accepts |
| `len_ticks`, `len_prefix` | the length prefix: exactly **2 n + 2** transitions, `n` work ticks pushed, at the loop with the suffix unread |
| `el_ticks`, `el_one` | one element: exactly **2 m + 2** transitions, `m` ticks and a separator |
| `elems_run` | **the counted loop, run to its continuation**: one work tick consumed per element, the numbers framed in order, the suffix preserved, at exactly `elemsCost ms` transitions |
| `listReader_run`, `listReader_success`, `listReader_success_initList` | the whole field at exactly `listCost ms` transitions, `framed ms` out, the **unconsumed suffix** in — from the `initList` configuration too |
| `decListBits_sound` | parsing determines the input: a successful decode exhibits the bits as prefix, elements and suffix |
| `halts_from`, `listReader_halts` | **the linear bound on every input**: at most **4 · \|bits\| + 1** transitions, with no well-formedness assumption |
| `decCountBits_tokensBits`, `decListBits_tokensBits` | the bit-level specification **is** `Encode.decListWith Encode.decNat`, through the coding |

Every transition count above is exact, and `elems_run` is proved by induction over the
element list, composing `el_one` and the loop step with `RunsTo.trans` — so the sequencing
lemma and the counted loop are load-bearing rather than decorative. The halting bound comes
from a measure (four per input bit, two per work tick, plus a label weight) that **every**
transition strictly decreases, which is why it holds on truncated lengths, partial and
malformed elements, zero-length fields and trailing suffixes alike.

## Computed

[`Examples`](../../Silmaril/Computability/Pds/ListStage/Examples.lean) runs the real
`Turing.TM2` step function in the kernel. The field `[1, 0]` — twelve bits, and literally
`tokensBits (encListWith encNat [1, 0])` — accepts in exactly **fifteen** transitions with
`framed [1, 0]` on the output stack, both other stacks empty, and a sixteenth transition
unavailable; the bound for twelve bits is 49. A zero-length field accepts in **three**. A
truncated prefix `00` rejects in **three**, with the tick it had already pushed still on the
work stack. A field announcing one element followed by the token `l` is still mid-pair at
`el2` after six transitions and **rejects** on the seventh. A field `[3]` followed by `l r`
stops at the end of the field and leaves the bits of `l r` on the input stack. The prefix and
the loop are chained by `RunsTo.trans` with their counts adding, and the whole program is
embedded in a machine with an extra label and run there — same fifteen transitions.

## What is still missing

1. **Acceptance completeness for the field machine.** `listReader_success` proves the machine
   accepts and produces the framed output **when the specification succeeds**, and
   `listReader_halts` proves it always halts; the converse — accepting *only* when the
   specification succeeds — is not proved for this machine, and needs a decoder-state
   invariant through the loop. [The bit stage](pds-bit-stage.md)'s `bitReader_halts` has that
   iff for the single number reader. Rejection is pinned down here only by the rejecting
   transition lemmas and the computed examples.
2. **Composition across differing stacks and states.** `Extends` lifts labels; a stage with a
   different stack family or state type still needs an embedding of those, which is not
   built.
3. **The rest of the grammar.** The field machine reads `decListWith decNat`. The target,
   rule, edge and query productions — nested length-prefixed fields — are not assembled,
   though they are the same two builders plus this loop; what they need is the label-disjoint
   union of several copies, which is exactly what `runSteps_relabel` supports.
4. **The validator, the work lists and the solver core as machines**: untouched.
5. **The number-to-word adapter**, **fuel arithmetic, allocation and simulation overhead**,
   and **a charged clock** (`Complexity.EXPTIME` is `HasTimeDecider .exponential`, which
   needs a `Program` plus a `PolynomialClock` bounding its steps on every input): all still
   open, as in [the bit stage](pds-bit-stage.md).

**No complexity-class claim.** A verified field machine with a linear transition bound is not
a decider, and nothing here asserts membership in any class.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
