module

public import Silmaril.Formats.ONNX.Defs

/-! # Structural checking and prefix resolution -/

public section

namespace Silmaril.Formats.ONNX

/-- Boolean checking decides the structural graph contract. -/
theorem Graph.checkStructure_iff {graph : Graph} :
    graph.checkStructure = true ↔ graph.StructurallyWellFormed := by
  simp [Graph.checkStructure]

/-- The suffix starts with the original scope and all outputs of the prefix. -/
theorem Node.inputsResolveInOrder_append {available : List ValueName} {earlier later : List Node} :
    InputsResolveInOrder available (earlier ++ later) ↔
      InputsResolveInOrder available earlier ∧
        InputsResolveInOrder (available ++ earlier.flatMap outputNames) later := by
  induction earlier generalizing available with
  | nil => simp [InputsResolveInOrder]
  | cons node rest ih => simp [InputsResolveInOrder, ih, List.append_assoc, and_assoc]

/-- A named node input is defined at graph entry or by a strictly earlier node. -/
theorem Graph.input_mem_of_prefix {graph : Graph} {earlier later : List Node} {node : Node}
    {name : ValueName} (h : graph.StructurallyWellFormed)
    (hnodes : graph.nodes = earlier ++ node :: later) (hinput : name ∈ node.inputNames) :
    name ∈ graph.entryNames ++ earlier.flatMap Node.outputNames := by
  obtain ⟨_, _, _, _, _, _, hresolve⟩ := h
  rw [hnodes] at hresolve
  exact (Node.inputsResolveInOrder_append.mp hresolve).2.1 name hinput

end Silmaril.Formats.ONNX
