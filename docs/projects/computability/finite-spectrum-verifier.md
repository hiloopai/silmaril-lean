# Counted verifier for binary finite-model spectra

[Verifier.Thms](../../../Silmaril/Computability/FiniteSpectrum/Verifier/Thms.lean) gives a verifier for
each fixed finite relational signature and closed first-order sentence with equality. The size word
is the nonempty, most-significant-bit-first binary representation of a positive integer `n`. The
certificate has one bit per relation and argument tuple on `Fin n`. Relations are laid out in symbol
order. Within a block, tuple indices are in increasing base-`n` order with the first coordinate
least significant. A nullary relation has one bit, including for `n = 1`. The empty signature has
a zero-length certificate.

`verify_value` agrees with canonical decoding and the existing exact-length model checker.
`verify_eq_true_iff` states when a particular certificate is accepted in terms of Mathlib
sentence satisfaction.
`mem_binarySpectrum_iff` connects existence of an accepted certificate to the semantic binary
spectrum. The two proofs compose with
[finite relational model checking](../../../Silmaril/Logic/FirstOrder/FiniteModelCheck/Thms.lean) and
[the certificate bound](../../../Silmaril/Computability/FiniteSpectrum/CertificateBounds/Thms.lean).

## Word-cost convention

Use an unsigned word RAM with two read-only input banks. Reading a cell returns a bit or the end
marker. Each read, move, addition, subtraction, multiplication, comparison, Boolean operation,
branch, and jump costs one instruction. A word instruction takes word operands and produces a word
result. The width for an input of `m` bits is
`2 + numberOfSymbols + (maxArity + 1) * m`. The bank interface exposes the addressable prefix of
each string and supplies end markers at and beyond its end. The verifier tests boundaries through
cell reads. The width is a parameter of the model and accommodates the verifier's counters and
cursors.

The signature and sentence specialize the control and register allocation before verification.
Term slots, arities, relation symbol numbers, and the dispatch among formula nodes are fixed.
The assignment for a formula uses one register per in-scope binder. `Fin.snoc` supplies the
new binder's register. Each quantifier keeps a descending domain counter and a Boolean accumulator.
The syntax depth bounds the number of active groups of these registers. Powers, lists of fixed
arities, and argument slots can be unrolled. The counted evaluation uses these instructions:

| Fragment | Charged instructions per case |
| --- | --- |
| Size scan | Read and branch on the leading bit. For each subsequent cell, read, check for end, multiply the accumulator by two, add the bit, advance, and loop. |
| Length check | Test the remaining count and read a certificate cell. When both the count and bit permit it, decrement, advance, and loop. Test for an end marker at the boundary. |
| Block size and block sum | Load the initial constant, multiply once per exponent successor, and add each block size to its suffix sum. |
| Tuple index | Read one assignment slot, multiply the suffix index by the size, and add the slot value for each coordinate. The empty tuple starts at zero. |
| Relation lookup | Add the block and tuple indices, reset the certificate cursor, and scan to that index using a decreasing counter. |
| Formula traversal | Compare two slots for equality. For implication, evaluate both children and combine their Boolean results. For a universal node, visit each assignment even after the accumulator becomes false. |

Each local charge of eight covers the listed case's word operations and its transfers of control.
The charges compose through `Run.bind` and `Run.charge`. These records represent instrumentation
of the word execution. Lean's own evaluation of the records also computes the instrumentation.
The value projections of the scans and of the quantified loop carry only their stated cursor,
counter, arithmetic, and Boolean state between iterations.

`verify_word_bound` bounds the size cursor and the instrumented arithmetic and loop registers.
A certificate cursor advanced from zero is at most the initial remaining count of its scan,
which the length check and lookup include in their peak bounds. The block and tuple proofs bound
intermediate powers, partial sums, and mixed-radix accumulators. In the tuple recurrence
`digit + n * suffix`, the product is bounded by the sum. The digit is less than `n`.
The size scan bounds each intermediate update by the final decoded size.

## Guarantees and scope

`verify_steps_budget` bounds the instrumented execution by a signature-dependent multiple of
the abstract budget from the certificate development. `verify_steps_binary` proves
`steps ≤ C * 2^((maxArity + quantifierDepth + 1) * m)` for every pair of bit strings,
where `C` depends only on the signature and sentence. Empty or zero-prefixed size words are
rejected at the first cell. A short certificate is rejected at its first end marker, and a
long certificate is rejected at the first excess bit. For a correct length `t`, the guard
inspects at most `t + 1` cells. Each relation lookup examines at most `t` cells. Thus even an
arbitrarily long rejected certificate incurs a charge bounded in terms of `m` alone.

The checked result ends at deterministic certificate verification in the word-cost model.
In the pinned CSLib multitape NTM model, the remaining machine obligations include realizing
word operations and scans on tapes, generating exactly the table's worth of guessed bits,
and proving both acceptance equivalence and an all-path step bound. NE here refers to
`⋃_{c > 0} NTIME(2^{c m})` in the ordinary machine model.

The Jones–Selman converse starts from a language in NE on canonical positive binary words
and gives a first-order sentence whose finite spectrum encodes that language. With both
directions of the spectrum characterization, Asser's complement question for spectra
relative to positive integers is equivalent to `NE = coNE`. Canonical positive bit strings
form a regular domain, so the restriction to that domain can be enforced separately when
taking complements of binary languages. Fagin's ESO characterization of NP concerns
isomorphism-invariant classes of encoded finite structures. It has a different input from a
binary word that gives only the size of a candidate model.
[Survey, arXiv:0907.5495v1](https://arxiv.org/abs/0907.5495v1)

## Checking

```sh
lake build --wfail +Silmaril.Computability.FiniteSpectrum.Verifier.Thms
make check CHECK_TARGETS='+Silmaril.Computability.FiniteSpectrum.Verifier.Thms'
```
