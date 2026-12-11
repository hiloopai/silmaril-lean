module

public import Silmaril.Logic.Lem.Core.Defs

/-! # The shared polymorphic universal symbol and its full interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Compile
open Core

inductive Quantifier : Scheme → Type where
  | all : Quantifier ⟨1, .arr (.arr (.param 0) .bool) .bool⟩

open Classical in
noncomputable def quantifierModel {T : TypeModel} : Model ⟨Quantifier⟩
  | _, .all, _ => fun f => decide (∀ x, f x = true)

end Silmaril.Logic.Lem.Indreln.Compile
