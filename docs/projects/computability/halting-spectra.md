# Halting spectra on natural-number inputs

The spectrum of a fixed `Nat.Partrec.Code` is the set of natural-number
inputs on which its partial evaluation is defined. The return value is
irrelevant. `isSpectrum_iff_re` identifies these sets exactly with Mathlib's
`REPred` on membership. `computablePred_iff_spectra` gives Post's theorem
in this setting. The set and its complement both have halting recognizers
exactly when membership has a total computable Boolean indicator.
[Definitions](../../../Silmaril/Computability/HaltingSpectrum/Defs.lean) ·
[Theorems](../../../Silmaril/Computability/HaltingSpectrum/Thms.lean) ·
[Mathlib's recursively enumerable predicates](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/RE.lean) ·
[Carneiro, *Formalizing Computability Theory via Partial Recursive Functions*](https://doi.org/10.4230/LIPIcs.ITP.2019.12)

`isSpectrum_iff_isBlankSpectrum` gives an equivalent presentation by a
total computable function from inputs to codes, with each generated code
run at input zero. Specialization uses Mathlib's s-m-n construction.
In the other direction, a single code implements generation followed by
universal evaluation. Both translations preserve the entire partial result.
[Mathlib's code, specialization and universal evaluation](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/PartrecCode.lean)

A Turing machine or binary lambda calculus adapter can supply
`halts : Program → Nat → Prop` with its chosen input encoding and
termination observation. `ModelSpectrum.transfer` consumes a translation
that preserves and reflects termination on every input of each source
program. Translating into Mathlib codes proves that model spectra are
recursively enumerable. Translating back proves that the model realizes
every recursively enumerable set. These obligations are per program. A
uniform compiler on encoded programs needs a separate computability proof.
The checked adapter example proves both directions for Mathlib's fuel-indexed
evaluator. The other examples cover the empty and full sets, specialization
at a particular input, and a blank-input halting index set whose complement
has no spectrum.
[Checked examples](../../../Silmaril/Computability/HaltingSpectrum/Examples.lean)

```sh
lake build --wfail +Silmaril.Computability.HaltingSpectrum.Examples
```

## Polynomial spectra follow-up

Use canonical binary input for the first theorem, with `0` represented by
the one-bit word `0` and positive numbers by their leading-one expansion.
The length is `Nat.log2 n + 1` including at zero. A unary formulation with
`1^n` uses length `n` and defines a separate resource bound. For a theorem
over all binary strings, validate the canonical form and reject invalid
encodings within the same time budget.

Fix a deterministic machine model and count its transitions on the input
word. Both sides of the intended equivalence quantify over one fixed machine.
A decider returns the correct accept or reject bit on every input within a
polynomial in the input length. A recognizer halts exactly on members and
has an accepting first-halt bound polynomial in that same length. To prove
the equivalence, establish these model operations and their cost bounds.

- Compile a decider into a recognizer that halts on accept and loops on reject.
  Prove exact halting and a polynomial overhead on accepting runs, including
  input initialization and result inspection.
- Given the recognizer and a polynomial clock, build a decider that runs
  through the inclusive deadline and rejects on timeout. Prove that it
  detects exactly the halts within the budget and that computing the clock,
  setting up the simulation, simulating, and returning the answer together
  take polynomial time in input length and deadline. Substituting the
  polynomial deadline gives a polynomial runtime on all inputs.

Reuse the measured-family first-halt and clock-correctness API by treating
each input as the initialized configuration of a fixed machine. For any
extension to generated blank-input machines, charge the generator's runtime
and the size of its output in the bounded simulation. Computability of
specialization alone supplies no such bounds.
[Measured-family API](https://github.com/hiloopai/silmaril-lean/pull/5964)

The equivalence under these operations would characterize polynomial time
in the chosen model. A standard `P` statement needs the operations proved
for a concrete standard machine model, or polynomial simulations connecting
the chosen model in both directions to such a model over the fixed encoding.
