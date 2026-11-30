module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Denotation.Thms
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Numbered.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Thms

/-! Denotational observations of the recovered Φ runner and numbered RVSDG. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op model)
open SeaOfNodes.MLIR (Word)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Blocks (Bank)
open Silmaril.MLIR.Arith (Width)

variable {regs : List (ValueSort Width)} {result : Width}
variable {p : Program Op regs (.data result)}

/-- The checked Φ columns of the emitted CF program preserve and reflect
membership of the word in the original loop denotation. -/
theorem Rows.mem_denote_iff_run (rows : Rows p) (input : Bank (regs := regs) model)
    (word : Word result) :
    word ∈ p.denote model input ↔
      ∃ cfFuel, rows.run (encodeValues input) cfFuel = some (.cons word .nil) :=
  (p.mem_denote_iff_native model input word).trans <| (CF.returns_iff p input word).symm.trans <|
    exists_congr fun fuel => Iff.of_eq (congrArg (· = _) (rows.run_eq (encodeValues input) fuel).symm)

/-- Reading the actual rows succeeds independently of the input. The recovered
runner returns the singleton word precisely when the denotation has that word. -/
theorem mem_denote_iff_readRows (input : Bank (regs := regs) model) (word : Word result) :
    word ∈ p.denote model input ↔
      ∃ rows, readRows p = some rows ∧
        ∃ cfFuel, rows.run (encodeValues input) cfFuel = some (.cons word .nil) := by
  obtain ⟨rows, recovered⟩ := readRows_exists p
  exact ⟨fun member => ⟨rows, recovered, (rows.mem_denote_iff_run input word).mp member⟩,
    fun ⟨checked, _, returned⟩ => (checked.mem_denote_iff_run input word).mpr returned⟩

/-- The original numbered RVSDG returns the same word with a finite θ bound. -/
theorem mem_denote_iff_numbered (input : Bank (regs := regs) model) (word : Word result) :
    word ∈ p.denote model input ↔
      ∃ thetaBound, (Numbered.lower p).run (Join.model model) thetaBound input =
        some (.cons word .nil) := by
  obtain ⟨rows, _⟩ := readRows_exists p
  exact (rows.mem_denote_iff_run input word).trans (rows.returns_iff_numbered input word)

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
