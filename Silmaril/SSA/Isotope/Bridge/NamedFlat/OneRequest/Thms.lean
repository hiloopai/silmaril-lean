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

**Composition.** `run_tree` is stated for primitives with a carrier in
`Type (u + 1)`, while the choice primitives work over `Type 0`. That gap is
closed by lifting result values
(`NamedFlat/ITree/Lift/Thms.lean`). The scoped RTL-level converse that uses
`elaborate_oneRequest'` is `compiledRegionValidity_iff_choiceObs` in
`NamedFlat/OneRequest/Observe/Thms.lean`. RTL equivalence or refinement and
unrestricted CFGs are not claimed.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (oneRequestBlock)

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V] [DecidableEq K]

omit [DecidableEq K] in
/-- An elaborated one-request block body is a syntactic one-request block. -/
theorem body_oneRequest' {labels n : Nat} (index : K → Option (Fin labels)) (names : Names V n)
    (β : CFG.Body V K F) (hb : β.oneRequest = true) {f : LambdaSSA.Flat F labels n}
    (h : body index names β = some f) : oneRequestBlock f = true :=
  body_oneRequest index names β hb h

omit [DecidableEq V] [DecidableEq K] in
/-- An accepted table: every entry of the tabulation is accepted. -/
theorem tabulate_some' {A : Type v} (count : Nat) (f : Fin count → Option A) {bs : Fin count → A}
    (h : tabulate count f = some bs) (i : Fin count) : f i = some (bs i) :=
  tabulate_some count f h i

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
