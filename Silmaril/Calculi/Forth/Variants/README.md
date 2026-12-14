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
