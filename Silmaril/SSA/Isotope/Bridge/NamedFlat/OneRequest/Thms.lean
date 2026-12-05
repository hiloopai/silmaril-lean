module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest

/-! # Elaborated one-request RTL tables are syntactic one-request graphs

`NamedFlat.elaborate` compiles a named cyclic RTL table into Isotope flat
code (`FiniteCFG`). This step is about RTL syntax only:

- `elaborate_oneRequest`: if every block of the table is
  `x := f(a); β` with `β` call-free (`CFG.oneRequestBlocks`, a boolean check
  on the written RTL), then every compiled block is a syntactic one-request
  block (`oneRequestBlock`). That is the block hypothesis of
  `Witness.regionValidity_iff_obs_syntactic`.
- `elaborate_entry`: an entry `br k arg` compiles to a jump whose label
  index and argument are the compiled ones.

**What is not composed, and why.** The RTL run equation `run_tree`
(`CFG.Cyclic.runSSA (treeModel instr) graph … = region instr env
target.erase`) is stated for a primitive with carrier `α : Type (u + 1)`.
The one-request converse observes `region (choicePrimitive pe ch) …` over
the `Type 0` carrier `RAtom α Φ`. Neither `run_tree` nor any other theorem
in the library relates RTL runs under `choicePrimitive` (or
`RepairedRegionValidity`) to RTL programs. An RTL observational converse
therefore still needs a universe-lifting transport of the interaction
semantics. RTL validity notions, RTL equivalence or refinement, and
unrestricted CFGs are not claimed here.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (oneRequestBlock)

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V] [DecidableEq K]

/-- **Every block of an elaborated one-request RTL table is a syntactic
one-request block.** -/
theorem elaborate_oneRequest' {n : Nat} (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n} (accepted : elaborate graph exits captures = some g)
    (hone : graph.oneRequestBlocks = true) (j : Fin graph.blocks.length) : oneRequestBlock (g.block j) = true :=
  elaborate_oneRequest graph exits captures accepted hone j

/-- An entry that jumps elaborates to a jump with the compiled argument. -/
theorem elaborate_entry' {n : Nat} (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n} (accepted : elaborate graph exits captures = some g)
    {k : K} {arg : Val V} (hentry : graph.entry = .term (.br k arg)) :
    ∃ i a, g.entry = .br i a ∧ labelIndex graph.blocks exits k = some i ∧ value (first captures) arg = some a :=
  elaborate_entry graph exits captures accepted hentry

end Silmaril.Isotope.Bridge.NamedFlat
