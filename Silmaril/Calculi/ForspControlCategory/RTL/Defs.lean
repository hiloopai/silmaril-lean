module

public import Silmaril.Calculi.ForspControlCategory.Institution.Thms
public import Silmaril.Calculi.ForspControl.RTL.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Thms

/-! # Compare cyclic register-transfer graphs by their entire least mutable result -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.RTL

open Silmaril.SSA.LambdaRTL CFG.Cyclic
open Silmaril.Semantics.NondeterministicTrace (TraceView)
open Silmaril.Logic.Institution

variable {V K F α : Type}

/-- The concrete machine uses the register file as its world. -/
def profile [DecidableEq V] (m : Model F Option α) : Profile α (StatefulSSA.Instr V F) where
  ops := StatefulSSA.Instr V F
  names := id
  base := ⟨V → α, ForspControl.RTL.input, StatefulSSA.step m⟩
  rel := Forsp.graph (ForspControl.RTL.handler m)
  exact := handler_exact (StatefulSSA.runInstr m)

/-- Projection by identity keeps the final register file. -/
def outcomes [DecidableEq V] [DecidableEq K] (m : Model F Option α) (g : CFG V K F) :
    Set ((V → α) × Transfer V K α) :=
  {io | (io.2, .unit) ∈ Adequacy.Paths.rtlLeast TraceView.part (toPartModel m) g io.1 id .unit}

/-- The extra boxed argument of the institutional entry is unused by
the register-effect translation. -/
def translateGraph [DecidableEq K] (exit : K → Nat) (φ : Observational.Sentence (CFG V K F)) :
    ForspCategory.Sentence (signature α (StatefulSSA.Instr V F)) :=
  compileSentence α (φ.map (StatefulSSA.graph exit))

end Silmaril.Calculi.ForspControlCategory.RTL
