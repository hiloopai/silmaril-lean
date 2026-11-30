module

import Silmaril.Formats.ONNX.Thms

/-! # Kernel-checked examples of top-level graph structure -/

namespace Silmaril.Formats.ONNX

private def input : ValueInfo := ⟨"x", .float32, [.symbolic "batch", .concrete 2]⟩
private def weight : Initializer := ⟨"scale", ⟨.float32, [2]⟩⟩
private def result : ValueInfo := ⟨"y", .float32, [.unknown, .concrete 2]⟩

private def first : Node :=
  { name := some "x"
    operator := ⟨"example.org", "Combine"⟩
    inputs := [some "x", none, some "scale"]
    outputs := [some "hidden", none, some "aux"] }

private def second : Node :=
  { name := some "scale"
    operator := first.operator
    inputs := [some "hidden", some "hidden", some "aux"]
    outputs := [some "y"] }

private def model : Model :=
  { irVersion := 10
    opsetImports := [⟨"example.org", 1⟩]
    graph :=
      { name := "x"
        inputs := [input]
        initializers := [weight]
        nodes := [first, second]
        outputs := [result, input, ⟨"scale", .float32, [.concrete 2]⟩] } }

private def graph : Graph := model.graph

-- One graph output from each kind of definition, plus repeated node input uses.
example : graph.checkStructure = true := by decide

example : Graph.checkStructure { graph with nodes := [], outputs := [input] } = true := by decide

-- Both port lists distinguish an explicitly empty middle slot from an absent trailing slot.
example : first.inputs[1]? = some none ∧ first.inputs[3]? = none := by decide
example : first.outputs[1]? = some none ∧ first.outputs[3]? = none := by decide

example : ConcreteShape.Index [] = Unit := rfl
example : ConcreteShape.Index [2, 0, 3] = (Fin 2 × Fin 0 × Fin 3 × Unit) := rfl

-- Forward reference, current-node reference, and a two-node cycle.
example : Graph.checkStructure { graph with nodes := [second, first] } = false := by decide
example : Graph.checkStructure { graph with
    nodes := [{ first with inputs := [some "hidden"] }, second] } = false := by decide
example : Graph.checkStructure { graph with
    nodes := [{ first with inputs := [some "y"] }, second] } = false := by decide

-- Single assignment, including the subset's disjoint graph input/initializer policy.
example : Graph.checkStructure { graph with inputs := [input, input] } = false := by decide
example : Graph.checkStructure { graph with initializers := [weight, weight] } = false := by decide
example : Graph.checkStructure { graph with
    initializers := [weight, { weight with name := "x" }] } = false := by decide
example : Graph.checkStructure { graph with
    nodes := [{ first with outputs := first.outputs ++ [some "hidden"] }, second] } = false := by
  decide
example : Graph.checkStructure { graph with
    nodes := [first, { second with outputs := [some "y", some "hidden"] }] } = false := by decide
example : Graph.checkStructure { graph with
    nodes := [first, { second with outputs := [some "y", some "scale"] }] } = false := by decide

-- Graph outputs must resolve and are distinct within their list.
example : Graph.checkStructure { graph with outputs := [result, result] } = false := by decide
example : Graph.checkStructure { graph with
    outputs := [{ result with name := "missing" }] } = false := by decide

-- A present empty port is rejected in either direction. Node labels are checked separately.
example : Graph.checkStructure { graph with
    nodes := [{ first with inputs := [some ""] }, second] } = false := by decide
example : Graph.checkStructure { graph with
    nodes := [{ first with outputs := first.outputs ++ [some ""] }, second] } = false := by decide
example : Graph.checkStructure { graph with
    nodes := [first, { second with name := first.name }] } = false := by decide
example : Graph.checkStructure { graph with
    nodes := [{ first with name := none }, { second with name := none }] } = true := by decide

end Silmaril.Formats.ONNX
