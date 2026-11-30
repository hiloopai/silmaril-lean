module

public import Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Models

/-! Native model extraction and the satisfaction square for the existing
numbered θ runtime observations under the local model laws. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible

open CategoryTheory
open Diamond.Institution (Signature)

universe u v w

variable {Data : Type u} {P Q R : Signature.{u, v} Data}

/-- The two local laws determine the structural part of the runtime. -/
theorem Model.induce_extract (m : Model.{u, v, w} P) : thetaRuntime m.extract = m.runtime :=
  Proofs.induce_extract m

/-- Relabelling the stored header preserves the readback law in the actual RVSDG reduct. -/
theorem Model.readExit_reduct (h : P ⟶ Q) (m : Model.{u, v, w} Q) :
    ReadExitLaw (P := P) (value := m.value) (RVSDG.Institution.reduct (opcodeMap h) m.runtime).run :=
  Proofs.readExit_reduct h m

/-- Use the existing RVSDG reduct. Routing is fixed by the opcode map, and the
readback law is preserved by relabelling the header it stores. -/
def Model.reduct (h : P ⟶ Q) (m : Model.{u, v, w} Q) : Model.{u, v, w} P where
  value := m.value
  run := (RVSDG.Institution.reduct (opcodeMap h) m.runtime).run
  route := m.route
  readExit := m.readExit_reduct h

theorem Model.runtime_reduct (h : P ⟶ Q) (m : Model.{u, v, w} Q) :
    (m.reduct h).runtime = RVSDG.Institution.reduct (opcodeMap h) m.runtime := rfl

theorem Model.extract_reduct (h : P ⟶ Q) (m : Model.{u, v, w} Q) :
    (m.reduct h).extract = Diamond.Institution.reduct h m.extract := rfl

@[simp] theorem Model.reduct_id (m : Model.{u, v, w} P) : m.reduct (𝟙 P) = m := by
  cases m with
  | mk value run route readExit =>
    unfold Model.reduct
    congr 1
    exact congrArg (fun h : target P ⟶ target P =>
      fun {_ _} op input => run (RVSDG.Institution.Signature.opcodeMap h op) input) (signatureMap_id P)

theorem Model.reduct_comp (h : P ⟶ Q) (k : Q ⟶ R) (m : Model.{u, v, w} R) :
    m.reduct (h ≫ k) = (m.reduct k).reduct h := by
  unfold Model.reduct
  congr 1
  exact congrArg (fun f : target P ⟶ target R =>
    fun {_ _} op input => m.run (RVSDG.Institution.Signature.opcodeMap f op) input) (signatureMap_comp h k)

/-- A native partial equation or termination sentence holds in the extracted
model exactly when its translation holds in the given target runtime. -/
theorem satisfaction (s : Loop.Institution.Sentence P) (m : Model.{u, v, w} P) :
    (translate s).Holds m.runtime ↔ s.Holds m.extract :=
  m.induce_extract ▸ satisfaction_induced s m.extract

/-- Translate and rename on the RVSDG side, or take the actual RVSDG reduct
and extract the native interpretation. The comparison preserves and reflects
the resulting observation, including equality of finite return relations. -/
theorem satisfaction_map (h : P ⟶ Q) (s : Loop.Institution.Sentence P) (m : Model.{u, v, w} Q) :
    ((translate s).map (signatureMap h)).Holds m.runtime ↔ s.Holds (m.reduct h).extract :=
  ((translate s).satisfaction (signatureMap h) m.runtime).trans (satisfaction s (m.reduct h))

end Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible
