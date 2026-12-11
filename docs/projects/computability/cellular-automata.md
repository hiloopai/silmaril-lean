# Two-dimensional cellular automata

`Silmaril.Automata.CA.Thms` exposes synchronous dynamics on configurations
`Int × Int → State`. A `Rule` supplies a finite list of relative offsets and
an update function that can read those offsets. `Rule.step_congr` gives the
sitewise locality property. `Rule.evolve_translate` shows that shifting a
configuration by any integer vector commutes with any number of generations.

A binary rule with a quiescent all-dead neighborhood can also run on finite
patterns. A `Pattern` lists live coordinates, with every unlisted site dead.
For each live site `q` and rule offset `d`, the sparse update considers `q - d`
because that site reads `q`. The update removes repeated candidates and applies
the same local rule at each candidate. All other sites read only dead cells.
`Pattern.evolve_toConfig` proves agreement with the infinite rule at every site
for any number of generations, including zero.

`Silmaril.Automata.CA.Life.Thms` checks that the neighborhood consists of the
eight distinct Moore offsets around the center. `Life.step_alive_iff` states
B3/S23 directly. The example theorems on the infinite lattice cover the block,
both distinct phases of the blinker, and one diagonal displacement of the glider
after four generations. The definitions require only Lean's core library.

```sh
lake build --wfail +Silmaril.Automata.CA.Life.Thms
```

The following Lean example evaluates the executable finite update.

```lean
module

meta import Silmaril.Automata.CA.Defs
meta import Silmaril.Automata.CA.Life.Defs

open Silmaril.Automata.CA

#eval (Life.glider.evolve Life.rule 4).sameCells (Life.glider.translate (1, 1))
```

Gustav A. Hedlund gives the shift-dynamics background for local rules in
“Endomorphisms and Automorphisms of the Shift Dynamical System,”
*Mathematical Systems Theory* 3 (1969), 320–375.
[DOI](https://doi.org/10.1007/BF01691062)

Martin Gardner describes John Conway's Game of Life and its rules in the
“Mathematical Games” column of *Scientific American* 223, no. 4 (1970), 120–123.
[DOI](https://doi.org/10.1038/scientificamerican1070-120)
