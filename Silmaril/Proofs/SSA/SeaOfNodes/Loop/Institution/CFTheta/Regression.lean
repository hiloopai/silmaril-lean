module

import Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta.Thms
import Silmaril.SSA.MLIR.CF.SwitchAssert.Denotation.Thms

namespace Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta

open CategoryTheory
open MLIR.CF.Institution (Profile SourceSentence concrete encodeResult observe sourceModel translateProgram)
open SeaOfNodes.MLIR (Word)
open Silmaril.MLIR.Arith (Width)

private def i8 : Width := ⟨8, by decide⟩
private abbrev word : Diamond.ValueSort Width := .data i8
private def boundary : Profile := ⟨[], i8, i8⟩

private inductive Op : Diamond.Signature.{0, 0} Width where
  | zero : Op [] word
  | reset : Op [] word
  | one : Op [] word
  | less : Op [word, word] .predicate

private abbrev localSig : Diamond.Institution.Signature.{0, 0} Width := ⟨Op⟩

private def realize : localSig ⟶ concrete :=
  ⟨fun
    | .zero | .reset => .arithmetic (.constant (0 : Word i8))
    | .one => .arithmetic (.constant (1 : Word i8))
    | .less => .ult i8⟩

private def realized : MLIR.CF.Institution.Signature := Over.mk realize

private def swap : localSig ⟶ localSig :=
  ⟨fun | .zero => .reset | .reset => .zero | .one => .one | .less => .less⟩

private def rename : realized ⟶ realized := Over.homMk swap (by
  change Diamond.Institution.Signature.Hom.mk (P := localSig) (Q := concrete)
      (fun op => realize.opcode (swap.opcode op)) =
    Diamond.Institution.Signature.Hom.mk (fun op => realize.opcode op)
  congr 1
  funext _ _ op
  cases op <;> rfl)

private theorem rename_ne_id : rename.left ≠ 𝟙 realized.left := by
  intro same
  have equal := congrArg (fun h : localSig ⟶ localSig => h.opcode Op.zero) same
  change Op.reset = Op.zero at equal
  cases equal

private def thetaModel : Theta.Institution.Admissible.Model.{0, 0, 0} realized.left where
  value := Word
  run := (thetaRuntime (sourceModel realized)).run
  route _ _ _ _ := rfl
  readExit _ _ _ := rfl

private theorem compatible : thetaModel.extract = sourceModel realized := rfl

-- Test 0 < latch and return the header's zero producer. With reset feedback,
-- initial latch 1 takes one backedge and initial latch 0 exits immediately.
private def loop (initial : Op [] word) (reset : Bool) : Program realized.left [] word where
  carried := [word]
  entrySigs := [[.value word]]
  headerSigs := [[.value word], [.value .predicate]]
  graph :=
    { preheader := .cons initial .nil .nil
      header := .cons .zero .nil
        (.cons .less (.cons (.output (0 : Fin 1) .head) (.cons (.arg .head) .nil)) .nil)
      phiInputs
        | .entry => .cons (.output (0 : Fin 1) .head) .nil
        | .backedge => .cons (if reset then .output (0 : Fin 2) .head else .arg .head) .nil
      predicate := .output (1 : Fin 2) .head
      result := .output (0 : Fin 2) .head }

private def equation : SourceSentence boundary realized.left :=
  ⟨.equation ⟨[], word, loop .one true, loop .zero true⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem cfEquation : (MLIR.CF.Institution.translate realized (equation.map rename.left)).Holds := by
  rw [MLIR.CF.Institution.translate_map rename]
  intro input
  cases input
  change observe (translateProgram (B := boundary) realized (loop .one true) rfl) .nil =
    observe (translateProgram (B := boundary) realized (loop .zero true) rfl) .nil
  have restart : observe (translateProgram (B := boundary) realized (loop .one true) rfl) .nil =
      Part.some (encodeResult (0 : Word i8)) :=
    (Silmaril.MLIR.CF.SwitchAssert.Cfg.denotePart_eq_some_iff _ _ _ _).mpr ⟨4, rfl⟩
  have immediate : observe (translateProgram (B := boundary) realized (loop .zero true) rfl) .nil =
      Part.some (encodeResult (0 : Word i8)) :=
    (Silmaril.MLIR.CF.SwitchAssert.Cfg.denotePart_eq_some_iff _ _ _ _).mpr ⟨3, rfl⟩
  exact restart.trans immediate.symm

private theorem thetaEquation :
    ((Theta.Institution.translate equation.val).map (Theta.Institution.signatureMap rename.left)).Holds
      thetaModel.runtime :=
  (satisfaction_map rename equation thetaModel compatible).mp cfEquation

private def termination : SourceSentence boundary realized.left :=
  ⟨.terminates (loop .one false), ⟨rfl, rfl, rfl⟩⟩

private theorem spinNoReturn (result : Word i8) :
    ¬ (loop .one false).graph.Returns (thetaModel.reduct rename.left).extract .nil result :=
  (loop .one false).graph.not_returns_of_backedge_invariant (thetaModel.reduct rename.left).extract .nil result
    (· = .cons (1 : Word i8) .nil) rfl
    (fun _ same => same.symm ▸ ⟨.cons (1 : Word i8) .nil, rfl, rfl⟩)

private theorem cfDoesNotTerminate :
    ¬ (MLIR.CF.Institution.translate realized (termination.map rename.left)).Holds := by
  intro holds
  have native := (cf_satisfaction_map rename termination thetaModel compatible).mp holds
  obtain ⟨result, returns⟩ := (terminates_holds_iff_returns (loop .one false) _).mp native .nil
  exact spinNoReturn result returns

private theorem thetaDoesNotTerminate :
    ¬ ((Theta.Institution.translate termination.val).map (Theta.Institution.signatureMap rename.left)).Holds
      thetaModel.runtime :=
  fun holds => cfDoesNotTerminate ((satisfaction_map rename termination thetaModel compatible).mpr holds)

end Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta
