module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Defs
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Institution.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Proofs

open CategoryTheory
open CF.Institution (Profile SourceSentence sourceModel encodeInput sourceInputs_encodeInput)
open Diamond.Institution (reduct)
open SeaOfNodes.MLIR (Word sourceInputs)
open Silmaril.MLIR.Arith (Env Width)

variable {B : Profile} {S T : CF.Institution.Signature}
variable {P Q : Diamond.Institution.Signature.{0, 0} Width}

theorem translateProgram_id (T : CF.Institution.Signature)
    (p : Loop.Institution.Program T.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) :
    translateProgram T (p.map (𝟙 T.left)) oneLatch = translateProgram T p oneLatch := by
  obtain ⟨carried, entrySigs, headerSigs, graph⟩ := p
  cases oneLatch
  simp only [translateProgram, Loop.Institution.Program.map, Loop.Institution.mapGraph_id]

theorem translateProgram_comp (h : P ⟶ Q) (k : Q ⟶ T.left)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) :
    translateProgram T (p.map (h ≫ k)) oneLatch = translateProgram T ((p.map h).map k) oneLatch := by
  obtain ⟨carried, entrySigs, headerSigs, graph⟩ := p
  cases oneLatch
  simp only [translateProgram, Loop.Institution.Program.map, Loop.Institution.mapGraph_comp]

theorem translateProgram_returns (S : CF.Institution.Signature)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram S p oneLatch).Returns input value ↔ p.graph.Returns (sourceModel S) (sourceInputs input) value := by
  obtain ⟨carried, entrySigs, headerSigs, graph⟩ := p
  cases oneLatch
  let target := translateProgram S ⟨_, _, _, graph⟩ rfl
  change (∃ fuel, target.rows.run input fuel = some (.cons value .nil)) ↔
    graph.Returns (sourceModel S) (sourceInputs input) value
  calc
    _ ↔ ∃ fuel, (Bank.lower target.graph).run evalOp fuel input = some (.cons value .nil) :=
      exists_congr fun fuel => by rw [target.rows.run_eq input fuel]
    _ ↔ target.graph.Returns CF.model (sourceInputs input) value :=
      (Bank.lower_returns_iff target.graph input value).symm
    _ ↔ _ :=
      (target.graph.returns_iff_mem_denote CF.model _ value).trans
        ((iff_of_eq (congrArg (value ∈ ·) (Loop.Institution.denote_mapGraph S.hom CF.model graph _))).trans
          (graph.returns_iff_mem_denote (sourceModel S) _ value).symm)

theorem translateProgram_returns_reduct (h : P ⟶ T.left)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram T (p.map h) oneLatch).Returns input value ↔
      p.graph.Returns (reduct h (sourceModel T)) (sourceInputs input) value := by
  refine (translateProgram_returns T (p.map h) oneLatch input value).trans ?_
  exact ((p.map h).graph.returns_iff_mem_denote (sourceModel T) _ value).trans
    ((iff_of_eq (congrArg (value ∈ ·) (Loop.Institution.denote_mapGraph h (sourceModel T) p.graph _))).trans
      (p.graph.returns_iff_mem_denote (reduct h (sourceModel T)) _ value).symm)

theorem translateProgram_returns_map (h : S.left ⟶ T.left)
    (compatible : reduct h (sourceModel T) = sourceModel S)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram T (p.map h) oneLatch).Returns input value ↔
      (translateProgram S p oneLatch).Returns input value := by
  have same : p.graph.Returns (reduct h (sourceModel T)) (sourceInputs input) value =
      p.graph.Returns (sourceModel S) (sourceInputs input) value := by
    congr 1
  exact (translateProgram_returns_reduct h p oneLatch input value).trans
    ((iff_of_eq same).trans (translateProgram_returns S p oneLatch input value).symm)

theorem satisfaction_reduct (h : P ⟶ T.left) (s : SourceSentence B P) :
    (translate T (s.map h)).Holds ↔ s.val.Holds (reduct h (sourceModel T)) := by
  obtain ⟨s, admitted⟩ := s
  cases s with
  | equation e =>
    obtain ⟨inputs, out, lhs, rhs⟩ := e
    obtain ⟨sameInputs, sameResult, leftLatch, rightLatch⟩ := admitted
    change inputs = inputSorts B.inputs at sameInputs
    change out = .data B.result at sameResult
    subst inputs
    subst out
    change (∀ input value, (translateProgram T (lhs.map h) leftLatch).Returns input value ↔
        (translateProgram T (rhs.map h) rightLatch).Returns input value) ↔
      (Loop.Institution.Equation.mk _ _ lhs rhs).Holds _
    refine Iff.trans ?_ (Loop.Institution.Equation.holds_iff_returns _ _).symm
    have atInput (input : Env B.inputs) (value : Word B.result) :=
      iff_congr (translateProgram_returns_reduct (T := T) h lhs leftLatch input value)
        (translateProgram_returns_reduct (T := T) h rhs rightLatch input value)
    constructor
    · intro holds input value
      have same := (atInput (encodeInput input) value).mp (holds (encodeInput input) value)
      erw [sourceInputs_encodeInput] at same
      exact same
    · intro holds input value
      exact (atInput input value).mpr (holds (sourceInputs input) value)
  | terminates p =>
    obtain ⟨sameInputs, sameResult, latch⟩ := admitted
    cases sameInputs
    cases sameResult
    change (∀ input, ∃ value, (translateProgram T (p.map h) latch).Returns input value) ↔
      (Loop.Institution.Sentence.terminates p).Holds _
    refine Iff.trans ?_ (Loop.Institution.terminates_holds_iff_returns p _).symm
    have atInput (input : Env B.inputs) :=
      exists_congr fun value => translateProgram_returns_reduct (T := T) h p latch input value
    constructor
    · intro holds input
      have returns := (atInput (encodeInput input)).mp (holds (encodeInput input))
      erw [sourceInputs_encodeInput] at returns
      exact returns
    · intro holds input
      exact (atInput input).mpr (holds (sourceInputs input))

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Proofs
