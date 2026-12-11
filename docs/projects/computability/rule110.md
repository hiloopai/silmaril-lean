# Rule 110 periodic tails and pure ether

Import `Silmaril.Automata.Cellular.Elementary.Rule110.Defs` for the row
constructors or `Silmaril.Automata.Cellular.Elementary.Rule110.Thms` for their
laws and the existing elementary automaton theorems.

## Initial rows and finite observations

`InitialRow` supplies a core start `a : Int`, a finite core of length `n`,
and two independently chosen nonempty words. Every word lists its cells in
increasing site order. The core occupies `[a, a + n)`. At `i < a` the left
word is indexed by `(i - a) % leftLength`, so its last cell is at `a - 1`.
At `i ≥ a + n` the right word is indexed by `(i - (a + n)) % rightLength`.
The construction takes each remainder in `Int` before converting it to a
list index. The two tails meet at `a` when the core is empty.

`observe (localRule rule110) t row.toConfig l w` samples the initial interval
`[l - t, l + w + t)` from the row. `observe_correct` identifies the result
with the width-`w` window at site `l` in the exact whole-line evolution.
`InitialRow.observe_eq_leftTail` and `InitialRow.observe_eq_rightTail` show
that a cone wholly in one tail gives the same result as that word repeated
over all of ℤ in the same phase.

## Pure ether

`ether` repeats `00010011011111` from site zero, a phase of the standard
background in Cook (2004), §3 and Figures 3–4. `step_ether` lifts a kernel
check on all 14 residues to every signed site. `evolve_ether` proves that
the cell at site `i` after any `t` steps equals the initial ether cell at
`i + 4t`. `evolve_ether_add_seven` gives period seven at every time for
the whole row.

## Remaining work toward weak universality

The row type describes the shape of Cook’s compiled initial state. Cook’s
compiler chooses a left word from the ossifier spacing, a right word from
the cyclic appendant list, and a core from the input data. Pure ether is
the periodic background on which those glider constructions run. The
results here cover row construction, finite observations and pure-ether
evolution.

1. Implement the compiler with exact bit words and seam phases, and connect
   its machine-level encoding to cyclic tag execution. Caius Folkerts’s
   upstream Lean development covers machine-level two-tag and cyclic-tag
   simulation and provides a reference for this stage. The exact Rule 110
   collision stage is a separate obligation.
   [Pinned machine-level source](https://github.com/caiusdfolkerts/research/blob/487611b97e9c0b59ee583b451e92130a789b2caa/mixed_volume_realization/source/matrix_mortality/undecidability/cyclic_tag.lean#L400)
2. Check the finite glider interactions and prove the phase, spacing and
   separation invariants that compose them into Cook’s unbounded collision
   schedule in the whole-line evolution.
3. Prove that the spatial word `01101001101000` occurs somewhere at some
   time if and only if the compiled source machine halts. This needs both
   production by the halting collision and exclusion of spurious occurrences
   in the initial row and throughout nonhalting evolution.

## Checks and sources

```sh
make check CHECK_TARGETS='+Silmaril.Automata.Cellular.Elementary.Rule110.Examples'
```

The checked examples exercise both seams, the empty core, light cones in
each tail and across both seams, and ether observations across site zero.

- Matthew Cook, *Universality in Elementary Cellular Automata*, Complex
  Systems **15** (2004), 1–40. [DOI](https://doi.org/10.25088/ComplexSystems.15.1.1)
- Matthew Cook, *A Concrete View of Rule 110 Computation*, EPTCS **1**
  (2009), 31–55. [arXiv:0906.3248](https://arxiv.org/abs/0906.3248)
