module

public import Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Defs
import Silmaril.SSA.SeaOfNodes.Diamond.Institution.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Proofs

open CategoryTheory
open Diamond.Institution (Signature eval_mapDataflow)
open RVSDG (Tuple)

universe u v w

variable {Data : Type u} {P Q : Signature.{u, v} Data}

theorem induce_extract (m : Model.{u, v, w} P) : thetaRuntime m.extract = m.runtime := by
  unfold thetaRuntime Model.runtime
  congr 1
  funext ins outs op input
  cases op with
  | pure op =>
    change .cons ((m.run (.pure op) input).get .head) .nil = m.run (.pure op) input
    cases m.run (.pure op) input with
    | cons value tail => cases tail; rfl
  | route inputs carried =>
    cases input with
    | cons flag payload => exact (m.route inputs carried flag payload).symm
  | readExit header result => exact (m.readExit header result input).symm

theorem readExit_reduct (h : P ⟶ Q) (m : Model.{u, v, w} Q) :
    ReadExitLaw (P := P) (value := m.value) (RVSDG.Institution.reduct (opcodeMap h) m.runtime).run := by
  intro args sigs out header result input
  let source := Diamond.Institution.reduct h m.extract
  change m.run (.readExit (Diamond.Institution.mapDataflow h header) result) input =
    .cons (Diamond.read source result input (header.eval source input PUnit.unit)) .nil
  exact (m.readExit (Diamond.Institution.mapDataflow h header) result input).trans
    (congrArg (fun locals => Tuple.cons (Diamond.read m.extract result input locals) .nil)
      (eval_mapDataflow h m.extract header input PUnit.unit))

end Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Proofs
