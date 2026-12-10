# TLA+ integer arithmetic

## Reference domain and checked laws

*Specifying Systems* §18.4 and Figure 18.6 specify `a \div b` and
`a % b` for every integer dividend `a` and every **positive integer**
divisor `b`. Their results are the unique integers `q` and `r` with
`a = b * q + r` and `0 ≤ r < b`. Figure 18.6 chooses the quotient
using this range and defines remainder by subtraction. For example,
`(-8) \div 3 = -3` and `(-8) % 3 = 1`. Figure 18.5b's exponent domain
admits the integer-base, natural-exponent slice whenever at least one
operand is nonzero. Figure 18.7 gives unary minus as subtraction from zero.
[Quotient and remainder, §18.4](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=362) ·
[Exponentiation, Fig. 18.5b](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=365) ·
[Naturals and Integers, Figs. 18.6–7](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=366)

- `Value.quotient_integer` and `Value.modulo_integer` return tagged Lean
  Euclidean `a / b` and `a % b` for tagged integers and `0 < b`.
  `Value.quotient_modulo_iff` proves the joint characterization for
  arbitrary integers `a, b, q, r` with `0 < b`.
  `Value.modulo_mem_intRange` gives membership in the tagged interval
  `0 .. (b - 1)`, and `Value.modulo_eq_sub_mul_quotient` proves the
  remainder-by-subtraction equation under the same premise.
- `Value.pow_integer` returns tagged `a ^ b.toNat` for tagged integers
  with `0 ≤ b` and `a ≠ 0 ∨ b ≠ 0`. Unary minus and multiplication have
  their integer equations for all integer operands.
- For a zero or negative divisor, a negative exponent, `0^0`, or a
  non-integer operand of these arithmetic operations, evaluation uses the
  caller's fixed `Unspecified` policy on the operation tag and original
  operand list. The policy may return any tagged value. Resolution and
  level checking handle operand shape and levels, so these cases can
  lower and have checked fallback equations.

[Tagged operations](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Scalars/Defs.lean) ·
[Tagged laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Scalars/Thms.lean)

## Source interpretation

`DataElab.IntegerSource.inputs` supplies a signature projection of the
standard modules at `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c`.
Callers attest the registry edges to that projection. Each signature
member uses its original source unit index, and `Integers` re-exports
`Naturals` via `EXTENDS`. For example, `^`, `%`, and `\div` have
`Naturals` member indices 4, 9, and 10, and prefix `-.` has `Integers`
member index 1. The external interpretation is keyed by the full resolved
signature declaration ID. The stub bodies only establish declaration
provenance. The signature assigns operand-dependent levels and the tagged
interpretation supplies the math. `IntegerSource.lowerState` checks
levels and lowers from that same signature registry. Use
`IntegerSource.external policy` with the tagged data and Boolean policies.
[Integer profile](../../../Silmaril/Logic/Temporal/TLA/DataElab/IntegerSource/Defs.lean) ·
[Pinned Naturals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla) ·
[Pinned Integers](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Integers.tla)

The gate downloads both exact source files and verifies their SHA-256
hashes. It parses and resolves the full bytes and checks declaration
indices, names, kinds, arities, the import edge, and fixture use sites
against the projection. It also checks that a foreign copy of the same
signature lacks an interpretation at the quotient call, and that
user-defined `^`, `\div`, and `%` expand their own source bodies.
It quotes the terms emitted by the level-checked lowering pass into
Lean and checks the resulting equations over arbitrary tagged policies
and valuations. The guarded quotient theorem assumes that the two
variable reads are tagged integers. A positive divisor returns the
quotient and every other integer divisor returns the ELSE branch.
[Source fixture](../../../tests/semantics/tla-integer-source/IntegerArithmetic.tla) ·
[Lean gate](../../../tests/semantics/tla-integer-source/IntegerArithmetic.lean) ·
[Hashes and runner](../../../tests/semantics/tla-integer-source/check.py)

The fixture proves that `(-(2^3)) \div 3` gives `-3`, `(-8) % 3` gives
`1`, and `(-1) \div 3` gives `-1`. By TLA+ precedence, the source
spelling `-(2^3) \div 3` applies unary minus after division and gives
`-2`. Separate equations check a negative base, a zero exponent on a
nonzero base, and the policy cases. These theorems use unbounded
integers. The pinned TLC Java override has its own fixed-width values
and error behavior. [Exact decimals](tla-exact-decimals.md) extend this
profile with the pinned Reals signature. Integer operators keep their
contracts there and use the policy on non-integral reals.
[Operator precedence, Table 6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=289) ·
[Pinned TLC Integers](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/Integers.java)

Run `python3 -I tests/semantics/tla-integer-source/check.py` with the
pinned Lean toolchain. The gate builds with `--wfail` and audits
transitive axioms of the reusable and source theorems against
`propext`, `Classical.choice`, and `Quot.sound`. It also runs from
`make check` when the integer profile or tagged numeric modules are in scope.
