module

import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Thms
import Silmaril.SSA.MLIR.Module.Symbols.Thms

/-! A signed word comparison with different incoming values at its join. -/

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL

open Silmaril.Machine.Lir (Memory Word)
open Silmaril.SSA.SeaOfNodes.Diamond
open Silmaril.Isotope.LambdaSSA.Semantics

private def signedMin : WordDiamond [[.value .predicate]] where
  dataflow := .cons .slt (.cons (.arg .head) (.cons (.arg (.tail .head)) .nil)) .nil
  predicate := .output (0 : Fin 1) .head
  phi := ⟨⟨.onFalse⟩, fun
    | .first => .arg (.tail .head)
    | .second => .arg .head⟩

private abbrev ScopedBody (ins : List (ValueSort Unit)) (out : ValueSort Unit) :=
  Silmaril.MLIR.Institution.Block (Silmaril.SSA.RVSDG.MLIR.Graph.signature (MLIR.source WordOp))
    (dataPorts ins).get (dataPorts [out]).get

private def scopedMin : Silmaril.MLIR.FuncOf ScopedBody :=
  ⟨inputs, word, MLIR.lower signedMin⟩

private def scopedModule : Silmaril.MLIR.FuncModule ScopedBody :=
  ⟨[("signed_min", scopedMin)], by decide⟩

example : scopedModule.find? "signed_min" = some scopedMin := rfl

example : scopedModule.signatures.find? "signed_min" = some ⟨[word, word], word⟩ := rfl

-- The false predecessor is stored first, but the true edge still carries x.
example : (lowerFunc signedMin).block? 1 = some ⟨[], [], .jump 3 [.arg 0]⟩ := rfl
example : (lowerFunc signedMin).block? 2 = some ⟨[], [], .jump 3 [.arg 1]⟩ := rfl

example : (lowerFunc signedMin).WellFormed := by decide

example : (LambdaSSA.lower signedMin).HasType (LambdaSSA.initialContext inputs)
    [LambdaSSA.sortCode word] := LambdaSSA.lower_hasType signedMin

example (mem : Memory) : (lower signedMin).oracle 0 [-2, 7] mem [-2] mem := by
  apply (lower_returns_iff_mlir signedMin (-2) 7 mem mem [-2]).mpr
  rw [MLIR.denote_eq]
  exact ⟨rfl, rfl⟩

example (mem : Memory) : (lower signedMin).oracle 0 [7, -2] mem [-2] mem := by
  apply (lower_returns_iff_mlir signedMin 7 (-2) mem mem [-2]).mpr
  rw [MLIR.denote_eq]
  exact ⟨rfl, rfl⟩

example (mem : Memory) :
    Region.Eval (LambdaSSA.instruction model) (LambdaSSA.inputEnv model (entry 7 (-2)))
      (LambdaSSA.lower signedMin) mem 0 (LambdaSSA.encode model (sort := word) (-2 : Word)) mem := by
  apply (lower_lambdaSSA_eval_iff_mlir signedMin 7 (-2) mem mem 0 _).mpr
  rw [MLIR.denote_eq]
  exact ⟨rfl, rfl, rfl⟩

end Silmaril.Machine.SeaOfNodes.Diamond.RTL
