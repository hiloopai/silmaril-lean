module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Institution.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution.Defs
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Thms

/-! Explicit Φ observations for the realized pure word loop profile. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution

open CF.Institution (Profile SourceSentence)
open SeaOfNodes.MLIR (Word)
open Silmaril.MLIR.Arith (Env Width)

variable {B : Profile}

/-- A concrete loop together with the checked, occurrence-indexed Φ rows
read from its emitted preheader and header. -/
structure TargetProgram (B : Profile) where
  entrySigs : List (List (Diamond.Ty Width))
  headerSigs : List (List (Diamond.Ty Width))
  graph : CF.Program B.inputs B.carried B.result entrySigs headerSigs
  rows : Bank.Phi.Rows graph

/-- Observe a singleton word returned by the actual Φ runner at some raw
CF block fuel. Each observation chooses its own finite witness. -/
def TargetProgram.Returns (p : TargetProgram B) (input : Env B.inputs) (value : Word B.result) : Prop :=
  ∃ fuel, p.rows.run input fuel = some (.cons value .nil)

inductive TargetSentence (B : Profile) where
  | equation (lhs rhs : TargetProgram B)
  | terminates (p : TargetProgram B)

def TargetSentence.Holds : TargetSentence B → Prop
  | .equation lhs rhs => ∀ input value, lhs.Returns input value ↔ rhs.Returns input value
  | .terminates p => ∀ input, ∃ value, p.Returns input value

/-- Realize the typed opcodes and read the Φ rows of the emitted loop. -/
def translateProgram (S : CF.Institution.Signature)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) : TargetProgram B := by
  obtain ⟨carried, entrySigs, headerSigs, graph⟩ := p
  cases oneLatch
  let g : CF.Program B.inputs B.carried B.result entrySigs headerSigs :=
    Loop.Institution.mapGraph S.hom graph
  exact ⟨entrySigs, headerSigs, g, (Bank.Phi.readRows g).get (by
    obtain ⟨rows, found⟩ := Bank.Phi.readRows_exists g
    rw [found]
    rfl)⟩

def translate (S : CF.Institution.Signature) (s : SourceSentence B S.left) : TargetSentence B := by
  obtain ⟨s, admitted⟩ := s
  cases s with
  | equation e =>
    obtain ⟨inputs, out, lhs, rhs⟩ := e
    obtain ⟨sameInputs, sameResult, leftLatch, rightLatch⟩ := admitted
    change inputs = inputSorts B.inputs at sameInputs
    change out = .data B.result at sameResult
    subst inputs
    subst out
    exact .equation (translateProgram S lhs leftLatch) (translateProgram S rhs rightLatch)
  | terminates p =>
    obtain ⟨sameInputs, sameResult, latch⟩ := admitted
    cases sameInputs
    cases sameResult
    exact .terminates (translateProgram S p latch)

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution
