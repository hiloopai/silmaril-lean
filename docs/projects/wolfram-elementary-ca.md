# Wolfram elementary cellular automata

Import `Silmaril.Automata.Cellular.Elementary.Defs` for executable definitions
and `Silmaril.Automata.Cellular.Elementary.Thms` for their laws. The declarations
are in `Silmaril.Automata.Cellular.Elementary`.

## Rule numbering and dynamics

`RuleNumber` is `Fin 256`. Use `ruleOfNat` to check natural-number input at the
boundary. It returns `none` exactly at 256 and above. A local rule consumes
three Booleans in left, center, right order. The neighborhood index is
`4 * left + 2 * center + right`, interpreting each Boolean as 0 or 1. The
output is the bit at that index, counting from the rule number's least
significant bit. Thus `000` uses bit 0, `111` uses bit 7, and reading the
digits of Rule 110 from `111` through `000` gives `01101110`.
`ruleNumber_localRule` and `localRule_ruleNumber` prove both round trips.
`rule110_local` proves the exact update formula
`(center || right) && !(left && center && right)` for every triple.

A configuration assigns a Boolean to each site in ℤ. `step rule config`
updates site `i` from the three old sites `i - 1`, `i`, and `i + 1`.
`evolve rule t config` applies that synchronous step `t` times.
Both operations specialize `Silmaril.Semantics.Cellular.RadiusOne` to Booleans.
`evolve_eq_of_agree` proves that the evolved cell at site `i` depends only on
the initial cells in the inclusive interval `[i - t, i + t]`.

## Finite observations

`observe rule t config left width` returns exactly `width` cells in increasing
site order starting at `left` at time `t`. It reads the initial configuration
on the half-open interval `[left - t, left + width + t)` and runs
`evolveWindow` on that list. Each finite step emits the centers of complete
triples, discarding one site at each edge and producing an empty list when
fewer than three cells are available. The initial configuration supplies the
margin values. Callers with a finite initial row can use `evolveWindow`
directly. It returns `row.length - 2 * t` cells (with subtraction on
naturals), starting `t` sites to the right of the initial row.

`evolveWindow_window` identifies the finite result with the corresponding
slice of any whole-line evolution extending the initial row.
`observe_correct` proves that the automatically sampled margin is sufficient
for every elementary rule, time, starting site, and width, including width
zero. This also covers rules whose all-zero background changes over time.

## Rule 110 finite-window computability

Import `Silmaril.Automata.Cellular.Elementary.Turing.Thms` for
`primrec_evolveWindow_rule110` and `tm2_evolveWindow_rule110`. One program in
Mathlib's TM2 model takes the singleton natural-number list
`[Encodable.encode (time, cells)]`, loaded by `Turing.PartrecToTM2.init`.
It halts with the singleton list encoding `evolveWindow (localRule rule110)
time cells`. The theorem uses Mathlib's stack encoding of lists of naturals
and provides a finite set supporting the program's control labels. The same
program handles every finite row and time, including empty windows.

## Checks and sources

```sh
make check CHECK_TARGETS='+Silmaril.Automata.Cellular.Elementary.Examples'
lake build --wfail +Silmaril.Automata.Cellular.Elementary.Turing.Thms
```

The examples check the Rule 110 table and its first seven rows from a single
live cell, opposite translations under rules 170 and 240, and the alternating
uniform background under Rule 1.

- Stephen Wolfram, *Statistical Mechanics of Cellular Automata*, Reviews of
  Modern Physics **55** (1983), 601–644. [DOI](https://doi.org/10.1103/RevModPhys.55.601)
- Stephen Wolfram, *A New Kind of Science*, Wolfram Media, 2002, pp. 53–55.
  [More Cellular Automata](https://www.wolframscience.com/nks/p53--more-cellular-automata/)
- Eric W. Weisstein, *Rule 110*, MathWorld.
  [Truth table and single-cell evolution](https://mathworld.wolfram.com/Rule110.html)
