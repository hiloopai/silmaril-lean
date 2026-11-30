module

import Silmaril.Languages.ONNX.Institution.Thms

/-! # A checked Boolean operator map between two profiles -/

namespace Silmaril.Languages.ONNX

open CategoryTheory Silmaril.Formats.ONNX Silmaril.Logic.Algebraic

private def scalarBool : TensorDesc := ⟨.bool, []⟩
private def flipOp : OperatorRef := ⟨"example.org", "Flip"⟩
private def notOp : OperatorRef := ⟨"", "Not"⟩

private def flipProfile : Signature :=
  ⟨7, [⟨"", 13⟩, ⟨"example.org", 1⟩], [⟨flipOp, 1, [scalarBool], scalarBool⟩],
    by decide, by decide, by decide⟩

private def notProfile : Signature :=
  ⟨8, [⟨"", 13⟩], [⟨notOp, 13, [scalarBool], scalarBool⟩],
    by decide, by decide, by decide⟩

private def flipNode (input output : ValueName) : Node :=
  { operator := flipOp, inputs := [some input], outputs := [some output] }

private def flipModel : Model :=
  { irVersion := 7, opsetImports := [⟨"example.org", 1⟩, ⟨"", 13⟩]
    graph :=
      { name := "flip_twice"
        inputs := [⟨"x", .bool, []⟩]
        initializers := []
        nodes := [flipNode "x" "y", flipNode "y" "z"]
        outputs := [⟨"z", .bool, []⟩] } }

example : Profile.AdmitsModel flipProfile flipModel (fun _ => scalarBool) := by decide

example : ¬ Profile.AdmitsModel flipProfile { flipModel with irVersion := 8 }
    (fun _ => scalarBool) := by decide

example : ¬ Profile.MatchesMetadata flipProfile
    { flipModel with opsetImports := flipModel.opsetImports ++ [⟨"", 13⟩] } := by decide

-- A row at version 1 cannot be used when this domain imports version 2.
example : ¬ Profile.Supports
    { (flipProfile : Profile) with
      opsetImports := [⟨"", 13⟩, ⟨"example.org", 2⟩]
      uniqueDomains := by decide
      positiveOpsets := by decide }
    flipOp [scalarBool] scalarBool := by decide

example : ¬ Profile.Supports flipProfile { flipOp with domain := "" } [scalarBool] scalarBool := by
  decide

example : ¬ Profile.SupportsNode flipProfile (fun _ => scalarBool)
    { flipNode "x" "y" with inputs := [some "x", none] } := by decide

example : ¬ Profile.SupportsNode flipProfile (fun _ => ⟨.bool, [2]⟩) (flipNode "x" "y") := by decide

private theorem flip_ports {n : Nat} {inputs : Fin n → TensorDesc} {output : TensorDesc}
    (op : Operator flipProfile n inputs output) :
    List.ofFn inputs = [scalarBool] ∧ output = scalarBool := by
  obtain ⟨_, _, _, _, hrow⟩ := op.property
  have hrow := List.mem_singleton.mp hrow
  exact ⟨congrArg Schema.inputs hrow, congrArg Schema.output hrow⟩

private def flipToNot : flipProfile ⟶ notProfile :=
  profileMap fun op => ⟨notOp, by
    obtain ⟨hinputs, houtput⟩ := flip_ports op
    rw [hinputs, houtput]
    decide⟩

private theorem not_arity {n : Nat} {inputs : Fin n → TensorDesc} {output : TensorDesc}
    (op : Operator notProfile n inputs output) : n = 1 := by
  obtain ⟨_, _, _, _, hrow⟩ := op.property
  have hrow := List.mem_singleton.mp hrow
  have hinputs := congrArg (List.length ∘ Schema.inputs) hrow
  simpa using hinputs

-- Only scalar Boolean ports are interpreted by an operator in this algebra.
private def boolNot : Interpretation notProfile where
  carrier _ := Bool
  operation op args := !(args (Fin.cast (not_arity op).symm 0))

private def flipSymbol : Operator flipProfile 1 (fun _ => scalarBool) scalarBool :=
  ⟨flipOp, by decide⟩

private def notSymbol : Operator notProfile 1 (fun _ => scalarBool) scalarBool :=
  ⟨notOp, by decide⟩

private def flipTwice : Sentence flipProfile :=
  ⟨1, fun _ => scalarBool, scalarBool,
    .app flipSymbol (fun _ => .app flipSymbol (fun _ => .var 0)), .var 0⟩

private def notTwice : Sentence notProfile :=
  ⟨1, fun _ => scalarBool, scalarBool,
    .app notSymbol (fun _ => .app notSymbol (fun _ => .var 0)), .var 0⟩

private def flipOnce : Sentence flipProfile :=
  ⟨1, fun _ => scalarBool, scalarBool, .app flipSymbol (fun _ => .var 0), .var 0⟩

-- Both operation occurrences in the sentence change domain and name.
example : translate flipToNot flipTwice = notTwice := rfl

example : Satisfies boolNot (translate flipToNot flipTwice) ∧
    Satisfies (reduct flipToNot boolNot) flipTwice := by
  have holds : Satisfies boolNot (translate flipToNot flipTwice) := by
    intro v
    change Bool.not (Bool.not (v (0 : Fin 1))) = v (0 : Fin 1)
    exact Bool.not_not _
  exact ⟨holds, (satisfaction flipToNot boolNot flipTwice).mp holds⟩

-- The map also reflects failure, witnessed by assigning false to the input.
example : ¬ Satisfies boolNot (translate flipToNot flipOnce) ∧
    ¬ Satisfies (reduct flipToNot boolNot) flipOnce := by
  have fails : ¬ Satisfies boolNot (translate flipToNot flipOnce) := by
    intro holds
    have h := holds (fun _ => false)
    change true = false at h
    cases h
  exact ⟨fails, fun holds => fails ((satisfaction flipToNot boolNot flipOnce).mpr holds)⟩

end Silmaril.Languages.ONNX
