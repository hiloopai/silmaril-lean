module

import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Thms

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution

open CategoryTheory
open CF.Institution (Profile SourceSentence concrete sourceModel)
open Diamond.Institution (reduct)
open SeaOfNodes.MLIR (Word)
open Silmaril.MLIR.Arith (Width)

private abbrev i1 : Width := ⟨1, by decide⟩
private abbrev bit : Diamond.ValueSort Width := .data i1
private def boundary : Profile := ⟨[], i1, i1⟩

private inductive Op : Diamond.Signature.{0, 0} Width where
  | zero : Op [] bit
  | one : Op [] bit
  | less : Op [bit, bit] .predicate
  | add : Op [bit, bit] bit
  | sub : Op [bit, bit] bit

private abbrev localSig : Diamond.Institution.Signature.{0, 0} Width := ⟨Op⟩

private def realize : localSig ⟶ concrete :=
  ⟨fun
    | .zero => .arithmetic (.constant (0 : Word i1))
    | .one => .arithmetic (.constant (1 : Word i1))
    | .less => .ult i1
    | .add => .arithmetic (.binary .addi)
    | .sub => .arithmetic (.binary .subi)⟩

private def realized : CF.Institution.Signature := Over.mk realize

private def swap : localSig ⟶ localSig :=
  ⟨fun | .zero => .zero | .one => .one | .less => .less | .add => .sub | .sub => .add⟩

private theorem swap_changes_lowered_opcode : CF.opcode (realize.opcode (swap.opcode Op.add)) ≠
    CF.opcode (realize.opcode Op.add) := by
  intro same
  cases same

private theorem compatible : reduct swap (sourceModel realized) = sourceModel realized := by
  change (⟨Word, fun op args => CF.model.run (realize.opcode (swap.opcode op)) args⟩ :
    Diamond.Model localSig.op) = ⟨Word, fun op args => CF.model.run (realize.opcode op) args⟩
  congr 1
  funext _ _ op args
  cases op with
  | add | sub =>
    cases args with | cons x tail =>
    cases tail with | cons y tail =>
    cases tail
    rcases BitVec.eq_zero_or_eq_one x with hx | hx <;>
      rcases BitVec.eq_zero_or_eq_one y with hy | hy <;> subst x <;> subst y <;> rfl
  | zero | one | less => rfl

-- While the latch is 1, either update it by 1 or feed it back unchanged.
private def loop (initial : Op [] bit) (update : Bool) : Loop.Institution.Program localSig [] bit where
  carried := [bit]
  entrySigs := [[.value bit]]
  headerSigs := [[.value bit], [.value bit], [.value .predicate], [.value bit]]
  graph :=
    { preheader := .cons initial .nil .nil
      header := .cons .zero .nil (.cons .one .nil
        (.cons .less (.cons (.output (0 : Fin 2) .head) (.cons (.arg .head) .nil))
          (.cons .add (.cons (.arg .head) (.cons (.output (1 : Fin 3) .head) .nil)) .nil)))
      phiInputs
        | .entry => .cons (.output (0 : Fin 1) .head) .nil
        | .backedge => .cons (if update then .output (3 : Fin 4) .head else .arg .head) .nil
      predicate := .output (2 : Fin 4) .head
      result := .arg .head }

private def equation : SourceSentence boundary localSig :=
  ⟨.equation ⟨[], bit, loop .one true, loop .zero true⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private def phiLoop (initial : Op [] bit) : TargetProgram boundary :=
  translateProgram realized ((loop initial true).map swap) rfl

private theorem phiBackedge : (phiLoop .one).rows.run .nil 4 = some (.cons 0 .nil) := rfl

private theorem phiBackedgeExhausted : (phiLoop .one).rows.run .nil 3 = none := rfl

private theorem phiImmediateExit : (phiLoop .zero).rows.run .nil 3 = some (.cons 0 .nil) := rfl

private theorem originalPhiReturn :
    (translateProgram (B := boundary) realized (loop .one true) rfl).Returns .nil 0 :=
  (translateProgram_returns_map (B := boundary) (S := realized) (T := realized)
    swap compatible (loop .one true) rfl .nil 0).mp ⟨4, phiBackedge⟩

private theorem phiEquation : (translate realized (equation.map swap)).Holds := by
  intro input value
  cases input
  change (phiLoop .one).Returns .nil value ↔ (phiLoop .zero).Returns .nil value
  have sameResult (initial : Op [] bit)
      (returns : (phiLoop initial).Returns .nil 0) : (phiLoop initial).Returns .nil value ↔ value = 0 := by
    have observe := translateProgram_returns (B := boundary) realized ((loop initial true).map swap) rfl .nil
    constructor
    · intro other
      exact Part.mem_unique
        ((Loop.Graph.returns_iff_mem_denote _ _ _ _).mp ((observe value).mp other))
        ((Loop.Graph.returns_iff_mem_denote _ _ _ _).mp ((observe 0).mp returns))
    · rintro rfl
      exact returns
  exact (sameResult .one ⟨4, phiBackedge⟩).trans (sameResult .zero ⟨3, phiImmediateExit⟩).symm

private theorem cfEquation : (CF.Institution.translate realized equation).Holds :=
  (cf_satisfaction_map (S := realized) (T := realized) swap compatible equation).mp phiEquation

private def termination : SourceSentence boundary localSig :=
  ⟨.terminates (loop .one false), ⟨rfl, rfl, rfl⟩⟩

private theorem cfDoesNotTerminate : ¬ (CF.Institution.translate realized termination).Holds := by
  intro holds
  have native := (CF.Institution.satisfaction_induced realized termination).mp holds
  obtain ⟨value, returns⟩ := (Loop.Institution.terminates_holds_iff_returns (loop .one false) _).mp native .nil
  exact (loop .one false).graph.not_returns_of_backedge_invariant (sourceModel realized) .nil value
    (· = .cons (1 : Word i1) .nil) rfl
    (fun _ same => same.symm ▸ ⟨.cons (1 : Word i1) .nil, rfl, rfl⟩) returns

private theorem phiDoesNotTerminate : ¬ (translate realized (termination.map swap)).Holds :=
  fun holds => cfDoesNotTerminate
    ((cf_satisfaction_map (S := realized) (T := realized) swap compatible termination).mp holds)

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution
