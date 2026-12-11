# Sparse LP and ILP minimization

The optimization API reuses the sparse integer rows and keys of the Farkas checker.
For integer assignments, `Problem.ilp_feasible_iff` connects directly to
`Integer.Feasible`, so the existing assignment and split checkers can still
certify source feasibility or infeasibility. The WIT carrier remains the
fixed-width `u32`/`s64` interface for the Farkas checker.
[Optimization API](../../../Silmaril/Logic/LinArith/Optimization/Thms.lean) · [Farkas checker](../../../Silmaril/Logic/LinArith/Thms.lean) · [Farkas carrier #886](https://github.com/hiloopai/silmaril-lean/pull/886) · [Integer split certificates #5708](https://github.com/hiloopai/silmaril-lean/pull/5708) · [Proof-producing solvers](../logic/proof-producing-solvers.md#tableaux-and-integer-certificates)

## Source and target conventions

- `Problem` minimizes a sparse linear objective over conjunctions of
  `a·x ≤ b`. Variables are unrestricted by default. Use `nonnegativeRow j`
  for `-xⱼ ≤ 0`, `nonpositiveRow j` for `xⱼ ≤ 0`, and two opposite rows for
  an equality. Both bounds and objective entries use exact arithmetic.
- `StandardProblem` minimizes a sparse linear objective over equalities
  with nonnegative variables. `toStandard` replaces every source occurrence
  of `xⱼ` with the difference of coordinates `3j` and `3j+1` and adds a
  nonnegative slack at `3i+2` to the equality for source row position `i`.
  Repeated keys contribute once per stored entry in either convention.
- Assignments are natural-number-indexed functions into `ℚ` for LP and
  `ℤ` for ILP. Every row and objective reads finitely many coordinates.
  ILP uses integer parts and slacks. `rowOfRat` accepts rational inputs
  by multiplying the row by the positive product of the reduced
  denominators of its coefficients and bound. This preserves the row
  judgment for rational assignments and for integer assignments cast to
  rationals. `Objective.ofRat` stores a numerator list and positive
  denominator and preserves the value of the rational objective. For
  integral data use existing rows and an objective with denominator one.

`Problem.lpTranslation` and `Problem.ilpTranslation` give feasible witness
maps in both directions and exact objective value equalities for each map.
A lift uses positive and negative parts and sets the slack to `b - a·x`.
Projection subtracts the two parts and is a left inverse of lifting. In the
other direction, different nonnegative decompositions can represent the same
source point.

`IsMin` requires an attained minimum. `IsApproxMin ε` requires a feasible
witness, `ε ≥ 0`, and a witness cost at most each feasible cost plus `ε`,
in the original cost units. The exact predicate is equivalent to the
approximate predicate at zero. The translation gives `feasible_iff`,
`lift_min_iff`, `project_min_iff`, `lift_approx_iff` and
`project_approx_iff`.

## Size measures and checked examples

`Size.columnCount` is the prefix size given by the largest mentioned key
plus one, with zero for empty support. It includes any holes in the key
space. `Size.entryCount` counts every stored entry, including explicit
zeros and duplicates. The translation preserves row count and uses exactly
twice the source entry count plus one entry per row. This count includes the
objective entries.

`Size.problemBits` budgets the column and row counts, sparse list lengths,
keys, signed coefficients and bounds, and objective denominator. A natural
number `n` uses the length of an Elias gamma code for `n+1`. A signed
integer adds a sign bit to its framed magnitude. `Size.ratRowBits` budgets
a raw rational row using the reduced numerators and denominators before
clearing. The size functions specify bit budgets. A serializer, decoder,
bit-complexity bounds for denominator clearing and translation, and bounds
on the size of feasible or optimal witnesses remain outside this API.

The optimization example minimizes `3x/2` subject to `x ≥ 0`, `y ≤ 0` and
`(-1/3)x + (-1/3)x ≤ -1/3`. Its rational minimum is `3/4` at
`x = 1/2`, and its integer minimum is `3/2` at `x = 1`. It checks exact
minima, attainable and too-small error bounds, and a standard-form integer
witness whose variable split differs from the canonical lift. The stored
entry counts are 5 and 13, and the input and translated sparse bit budgets
are 72 and 158 after denominator clearing. The split-certificate example
`2x = 1` also transports LP feasibility and ILP infeasibility to standard
form. [Lean examples](../../../Silmaril/Logic/LinArith/Optimization/Examples.lean)

Run the examples and the transitive axiom guards from the repository root.

```sh
lake build --wfail +Silmaril.Logic.LinArith.Optimization.Audits
make check CHECK_TARGETS='+Silmaril.Logic.LinArith.Optimization.Audits'
```

This is a semantics and translation API. Solver search, general certificates
of optimality, complexity bounds and SAT–ILP reductions remain open here.
