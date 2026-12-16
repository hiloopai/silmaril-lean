module

public import Silmaril.Logic.Hoare.Transport.Reindex

/-! # Interpret code through a selected program in any existing logic -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Implementation

open Typed

/-- Optional typed code map. Programs themselves need no translation. -/
structure Selection (P D : Program) where
  input : P.Input → D.Input
  output : P.Output → D.Output
  code : ∀ {i o}, P.Code i o → D.Code (input i) (output o)

namespace Selection

abbrev plain {C D : Type*} (pick : C → D) : Selection (Program.plain C) (Program.plain D) :=
  ⟨id, id, pick⟩

variable {P D E : Program} (s : Selection P D)

def comp (t : Selection D E) : Selection P E :=
  ⟨t.input ∘ s.input, t.output ∘ s.output, fun c => t.code (s.code c)⟩

/-- Use the target semantics as the definition of the source logic.
Use simulation instead when a separate source interpretation is given. -/
abbrev logic (L : HoareLogic D) := Transport.reindex P L s.input s.output s.code

abbrev refinement (L : HoareLogic D) := Transport.lowering P L s.input s.output s.code

theorem comp_logic (t : Selection D E) (L : HoareLogic E) :
    (s.comp t).logic L = s.logic (t.logic L) := rfl

theorem comp_refinement (t : Selection D E) (T : HoareLogic E) :
    (s.comp t).refinement T = (s.refinement (t.logic T)).comp (t.refinement T) := rfl

end Selection
end Silmaril.Logic.Hoare.Implementation
