# Hoare logic for an individual compiled function

A program can be the function itself. [`Typed.Program`][program]
requires only two index types and a family of code types. Use
`Program.plain {obj : Object // oneFunction obj}` when the code
already carries its interface, or `Program.of Code` for a family
indexed by argument and result types. Neither requires a translation
to SSA, a sequencing operation, or a calling convention.

## Try a selected function

The [example machine][object] represents an image as a list of
instruction lists. `Single` is the subtype with exactly one function.
`Selected` pairs an unchecked slot with a whole image. In this
example slot 2 adds 7 to the argument register and returns. Slot 0
faults and slot 1 loops. The proof covers **every input**, including
arbitrary contents of a saved register and memory.

Save this as `Client.lean`.

```lean
import Silmaril.Logic.Hoare.Implementation.Examples
import Silmaril.Logic.Hoare.Transport.Institution

open Silmaril.Logic.Hoare
open Implementation Implementation.Example Typed

def table : Selected := ⟨2, [[], [.loop], [.add 7, .ret]]⟩

example : Plain.TotalCorrectness (Plain.logicFor Selected images)
    Set.univ table (contract 7) :=
  selected_total (show Selects (add 7) table from rfl)

example : Plain.TotalCorrectness viaImage Set.univ (add 7) (contract 7) :=
  total_iff_le_wp.mpr (installed_wp 7)

open CategoryTheory

abbrev source := Transport.System.of spec.logic
abbrev target := Transport.System.of images.logic
def compiler : source ⟶ target := implementation

example (s : Transport.Sentence source) (h : s.Valid) :
    (s.map compiler).Valid := h.map compiler

#print axioms simulation_iff
#print axioms Simulation.chain_post
#print axioms Example.selected_total
```

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Hoare.Implementation.Examples"
lake --wfail build +Silmaril.Logic.Hoare.Transport.Institution
lake env leanchecker --fresh Silmaril.Logic.Hoare.Implementation.Examples
lake env lean -DwarningAsError=true Client.lean
```

[`Example.selected_total`][examples] works with any slot and any
surrounding functions if lookup returns the specified body.
`implementation_post` calculates the result test and both frame
equalities of the composed logic map. The same header checks three
limits.

| Theorem | What goes wrong |
|---|---|
| `missing` | An invalid slot faults on every input, even with a trivial postcondition. |
| `loop_fails_total` | A well-formed one-function table can contain a loop. Partial correctness allows nonprogress. |
| `clobber_result`, `clobber_fails_frame` | An implementation of the identity function can preserve its result while clearing a saved register. |

## Choose the meaning of the program

Import [`Silmaril.Logic.Hoare.Implementation.Thms`][api] and open
`Silmaril.Logic.Hoare.Implementation`.

1. **Use an existing logic.** A [`Selection P D`][selection] maps
   the interface indices and code. If evaluation is *defined* by
   selection, use `(Selection.plain pick).logic L`. It uses
   [`Transport.reindex`][reindex] and inherits WLP and WP whenever
   `L` provides them. `Selection.comp_logic` and `comp_refinement`
   identify staged and direct interpretation. `Transport.lowering_exact`
   and `Exact.sound` let a selected target derivation serve as a
   certificate with `Translation.pullProofs`.
2. **Compare independent meanings.** [`Execution P`][defs] supplies
   input and exit types and a nonempty [boundary behavior][behavior]
   for each invocation. Use `Execution.plain run` for unindexed code.
   Each proposed pair of programs can have different indices, input
   states and exits. Prove `Simulation R (M.eval c) (N.eval d)` at
   the pair of interest. There is no requirement to choose an
   implementation for every other program.
3. **Build a reusable logic map.** With a uniform selection and a
   projection of concrete inputs, [`ofSelector`][selector] turns
   simulations into a `Transport.Refinement`. The precondition maps
   by inverse image. The post requires a decoding and checks all
   decodings against the projected entry. These arrows compose in
   the existing [category and institution][transport].

## What independent comparison proves

The existing [`Function.Representation`][repr] relates entries and
decodes exits using both initial states. `Simulation` requires an
encoding for each abstract input. At **every** related entry pair,

* each concrete return has a decoding and every decoding is a
  possible abstract return,
* any concrete fault implies a possible abstract fault,
* any concrete nonprogress implies possible abstract nonprogress.

[`simulation_iff`][sim] characterizes these conditions by input
coverage and transport of **all** postcondition tests with independent
policies for faults and nonprogress. Its converse uses singleton inputs.
This test family is stronger than testing only partial and total
validity. [`Simulation.mapPartial`, `mapMust`, `mapTotal`][rules]
specialize it. A total judgment implies an actual exit by
`Execution.total_has_exit`.

For a many-to-many entry relation, `R.lowerPre p` admits an encoding
of any source input in `p`. `R.lowerPost p q` tests every such input
encoded by the actual entry. The guard matters when inputs share an
encoding. `Simulation.comp` composes through a common intermediate
program. `chain_assoc` and `chain_pre` hold globally.
`Simulation.chain_post` identifies the two ways of translating a
post on **reachable returns**, where intermediate decodings exist.

## Check the frame

* For an endpoint relation such as “the saved register is unchanged,”
  prove `PreservesFrame R f g`. Each allowed decoding that satisfies
  the source frame must satisfy the concrete frame. Use
  `PreservesFrame.comp`, `Simulation.framedPartial` and `framedTotal`.
  [`saved`][frame] rejects changes to an extra component. `sim_carry`
  verifies this representation for arbitrary nondeterministic behavior.
* For an already framed separating conjunction, `Simulation.map_sep`
  uses a projection that maps joins and lifts splits of each given
  whole. See [`Transport.preservesSep_iff` and `PreservesSep.comp`][sep].
  This alone does not establish a program's locality or protect hidden
  concrete state.

The example is synthetic. It models neither binary parsing nor linking,
relocations or a real instruction set. A backend must justify that its
observations account for every execution, including faults and diverging
or stuck runs. Endpoint frame checks say nothing about transient writes.
See [function contracts][fn] for calling conventions. This generic
library is new Silmaril work. [Neel Krishnaswami][notice] authored the
calculi used in the separate [SSA and CSL application][ssa].

[program]: ../../Silmaril/Logic/Hoare/Typed/Defs.lean
[object]: ../../Silmaril/Logic/Hoare/Implementation/Object.lean
[examples]: ../../Silmaril/Logic/Hoare/Implementation/Examples.lean
[api]: ../../Silmaril/Logic/Hoare/Implementation/Thms.lean
[selection]: ../../Silmaril/Logic/Hoare/Implementation/Selection.lean
[reindex]: ../../Silmaril/Logic/Hoare/Transport/Reindex.lean
[defs]: ../../Silmaril/Logic/Hoare/Implementation/Defs.lean
[behavior]: ../../Silmaril/Logic/Hoare/Fragment/Behavior.lean
[selector]: ../../Silmaril/Logic/Hoare/Implementation/Refinement.lean
[transport]: hoare-transport.md
[repr]: ../../Silmaril/Logic/Hoare/Function/Representation.lean
[sim]: ../../Silmaril/Logic/Hoare/Implementation/Simulation.lean
[rules]: ../../Silmaril/Logic/Hoare/Implementation/Rules.lean
[frame]: ../../Silmaril/Logic/Hoare/Implementation/Frame.lean
[sep]: ../../Silmaril/Logic/Hoare/Transport/Separation.lean
[fn]: functions.md
[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
[ssa]: hoare-instances.md
