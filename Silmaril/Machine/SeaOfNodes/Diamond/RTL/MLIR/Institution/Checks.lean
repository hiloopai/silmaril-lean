module

import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Institution.Thms

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution

open CategoryTheory
open Silmaril.Machine.Lir (Word)
open Silmaril.SSA.SeaOfNodes.Diamond
open Silmaril.SSA.RVSDG.MLIR.Graph (toAssignment)
open Silmaril.SSA.RVSDG.MLIR.Graph.Op (simple)
open Silmaril.MLIR.Institution.Return (classic)

-- The true edge returns an arithmetic result. The false edge returns the
-- second input. The predecessor table stores the false edge first.
private def addOnTrue : WordDiamond [[.value .predicate], [.value word]] where
  dataflow := .cons .slt (.cons (.arg .head) (.cons (.arg (.tail .head)) .nil))
    (.cons .add (.cons (.arg .head) (.cons (.arg (.tail .head)) .nil)) .nil)
  predicate := .output (0 : Fin 2) .head
  phi := ⟨⟨.onFalse⟩, fun
    | .first => .arg (.tail .head)
    | .second => .output (1 : Fin 2) .head⟩

example : transport.symbol (simple (Opcode.pure WordOp.add)) =
    includeWord.symbol (WordCode.binary .addi) := rfl

example : (transported addOnTrue (0 : Fin 1)).denote targetModel (toAssignment (entry (-2) 7)) = (5 : Word) := by
  rw [transported_denote, MLIR.denote_eq]
  rfl

example : (transported addOnTrue (0 : Fin 1)).denote targetModel (toAssignment (entry 7 (-2))) = (-2 : Word) := by
  rw [transported_denote, MLIR.denote_eq]
  rfl

example :
    ¬ (classic Bool).Sat target (Discrete.mk targetModel)
      ((classic Bool).Sen.map transport (call addOnTrue (-2) 7 5 false true)) := by
  rw [sent_call_holds]
  exact fun h => Bool.noConfusion h.2

end Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution
