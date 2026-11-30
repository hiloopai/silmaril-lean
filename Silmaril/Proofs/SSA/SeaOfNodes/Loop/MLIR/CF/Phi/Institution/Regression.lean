module

import Silmaril.SSA.SeaOfNodes.Diamond.Institution.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Category.Thms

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
  | reset : Op [] bit
  | less : Op [bit, bit] .predicate
  | add : Op [bit, bit] bit
  | sub : Op [bit, bit] bit

private abbrev localSig : Diamond.Institution.Signature.{0, 0} Width := ⟨Op⟩

private def realize : localSig ⟶ concrete :=
  ⟨fun
    | .zero | .reset => .arithmetic (.constant (0 : Word i1))
    | .one => .arithmetic (.constant (1 : Word i1))
    | .less => .ult i1
    | .add => .arithmetic (.binary .addi)
    | .sub => .arithmetic (.binary .subi)⟩

private def realized : CF.Institution.Signature := Over.mk realize

private def swap : localSig ⟶ localSig :=
  ⟨fun | .add => .sub | .sub => .add | op => op⟩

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
  | zero | one | reset | less => rfl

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

private def swapZeros : localSig ⟶ localSig :=
  ⟨fun | .zero => .reset | .reset => .zero | op => op⟩

private def swapZeroOne : localSig ⟶ localSig :=
  ⟨fun | .zero => .one | .one => .zero | op => op⟩

private def middle : CF.Institution.Signature := Over.mk (swapZeroOne ≫ realize)
private def start : CF.Institution.Signature := Over.mk (swapZeros ≫ middle.hom)
private def first : start ⟶ middle := Over.homMk swapZeros rfl
private def second : middle ⟶ realized := Over.homMk swapZeroOne rfl

example : first.left ≠ 𝟙 localSig ∧ second.left ≠ 𝟙 localSig := by
  constructor <;> intro same <;> cases congrArg (fun h : localSig ⟶ localSig => h.opcode Op.zero) same

-- The chosen order initializes the latch to 1, then feeds back and returns 0.
-- In reverse order the initial latch is 0, the threshold is 1, and it exits with 1.
private def resetLoop : Loop.Institution.Program localSig [] bit where
  carried := [bit]
  entrySigs := [[.value bit]]
  headerSigs := [[.value bit], [.value .predicate]]
  graph :=
    { preheader := .cons .reset .nil .nil
      header := .cons .zero .nil
        (.cons .less (.cons (.output (0 : Fin 1) .head) (.cons (.arg .head) .nil)) .nil)
      phiInputs
        | .entry => .cons (.output (0 : Fin 1) .head) .nil
        | .backedge => .cons (.output (0 : Fin 2) .head) .nil
      predicate := .output (1 : Fin 2) .head
      result := .output (0 : Fin 2) .head }

private def resetSentence : SourceSentence boundary start.left :=
  ⟨.terminates resetLoop, ⟨rfl, rfl, rfl⟩⟩

example : translate realized (resetSentence.map (first ≫ second).left) =
    translate realized ((resetSentence.map first.left).map second.left) :=
  translate_comp first.left second.left resetSentence

example : translate realized ((resetSentence.map first.left).map second.left) =
    translate start resetSentence :=
  (translate_map second _).trans (translate_map first _)

private def successive : TargetProgram boundary :=
  translateProgram realized ((resetLoop.map first.left).map second.left) rfl

private def composite : TargetProgram boundary :=
  translateProgram realized (resetLoop.map (first ≫ second).left) rfl

example : translateProgram (B := boundary) start (resetLoop.map (𝟙 start.left)) rfl =
    translateProgram (B := boundary) start resetLoop rfl :=
  translateProgram_id (B := boundary) start resetLoop rfl

example : composite = successive :=
  translateProgram_comp (B := boundary) (T := realized) first.left second.left resetLoop rfl

example : successive.rows.run .nil 3 = none := rfl

private theorem successiveReturns : successive.rows.run .nil 4 = some (.cons 0 .nil) := rfl

example : composite.rows.run .nil 4 = some (.cons 0 .nil) :=
  (translateProgram_run_comp (B := boundary) (T := realized) first.left second.left resetLoop rfl .nil 4).trans
    successiveReturns

example : (translateProgram (B := boundary) realized (resetLoop.map (second.left ≫ first.left))
    rfl).rows.run .nil 3 = some (.cons 1 .nil) := rfl

private def thetaModel : Loop.Theta.Institution.Admissible.Model.{0, 0, 0} realized.left where
  value := Word
  run := (Loop.thetaRuntime (sourceModel realized)).run
  route _ _ _ _ := rfl
  readExit _ _ _ := rfl

example : thetaModel.reduct (𝟙 realized.left) = thetaModel := thetaModel.reduct_id

example : (thetaModel.reduct (first ≫ second).left).runtime =
    ((thetaModel.reduct second.left).reduct first.left).runtime :=
  congrArg Loop.Theta.Institution.Admissible.Model.runtime
    (thetaModel.reduct_comp first.left second.left)

example : reduct (first ≫ second).left (sourceModel realized) =
    reduct first.left (reduct second.left (sourceModel realized)) :=
  Diamond.Institution.reduct_comp first.left second.left (sourceModel realized)

example : ((thetaModel.reduct second.left).reduct first.left).extract.run Op.reset .nil = (1 : Word i1) := rfl

example : resetLoop.graph.Returns (reduct first.left (reduct second.left (sourceModel realized)))
    .nil (0 : Word i1) :=
  (translateProgram_returns_comp (B := boundary) (T := realized) first.left second.left
    resetLoop rfl .nil 0).mp ⟨4, successiveReturns⟩

private theorem successiveTerminates : (translate realized ((resetSentence.map first.left).map second.left)).Holds := by
  intro input
  cases input
  exact ⟨0, 4, successiveReturns⟩

example : resetSentence.val.Holds ((thetaModel.reduct second.left).reduct first.left).extract :=
  (theta_satisfaction_comp first.left second.left resetSentence thetaModel rfl).mp successiveTerminates

example : (((Loop.Theta.Institution.translate resetSentence.val).map
    (Loop.Theta.Institution.signatureMap first.left)).map
    (Loop.Theta.Institution.signatureMap second.left)).Holds thetaModel.runtime := by
  rw [← RVSDG.NestedTheta.Institution.RuntimeObservation.Sentence.map_comp,
    ← Loop.Theta.Institution.signatureMap_comp]
  apply (theta_satisfaction_map (first ≫ second) resetSentence thetaModel rfl).mp
  change (translate realized (resetSentence.map (first.left ≫ second.left))).Holds
  rw [translate_comp first.left second.left]
  exact successiveTerminates

section Varying

open Silmaril.Logic.Institution
open SeaOfNodes.MLIR.Lowering (OpcodeMap)
open Silmaril.MLIR.Pure (Code Eval OpSignature)

private inductive Tagged : OpSignature where
  | tag {ins out} : CF.TargetOp ins out → Tagged ins out

private def emit : OpcodeMap localSig.op CF.TargetOp := fun op => CF.opcode (realize.opcode op)
private def emitTagged : OpcodeMap localSig.op Tagged := fun op => .tag (emit op)
private def evalTagged : Eval Tagged := fun | .tag op => CF.evalOp op

private def rename : Reindex.OpcodeHom CF.TargetOp Tagged
  | _, _, .original (.binary w .addi) => .tag (.original (.binary w .subi))
  | _, _, .original (.binary w .subi) => .tag (.original (.binary w .addi))
  | _, _, op => .tag op

private theorem realizesSwap : @Reindex.Realizes CF.TargetOp Tagged localSig localSig rename swap emit emitTagged := by
  intro _ _ op
  cases op <;> rfl

private theorem interpretsTagged : Reindex.Interprets realized emitTagged evalTagged :=
  fun _ _ => rfl

private def varying : Reindex.Program boundary CF.TargetOp :=
  Reindex.translateProgram emit (loop .one true) rfl

-- Inspect the fourth binding of the actual emitted header.
private def fourth {Target : OpSignature} {Term : List Width → Type} {Γ : List Width}
    (code : Code Target Term Γ) : Option ((ins : List Width) × (out : Width) × Target ins out) :=
  match code with
  | .letOp _ _ (.letOp _ _ (.letOp _ _ (.letOp (args := ins) (w := out) op _ _))) =>
    some ⟨ins, out, op⟩
  | _ => none

example : fourth varying.header = some ⟨[i1, i1], i1, .original (.binary i1 .addi)⟩ := rfl

example : fourth (varying.map rename).header = some ⟨[i1, i1], i1, .tag (.original (.binary i1 .subi))⟩ := rfl

example : (Reindex.translate emit equation).map rename = Reindex.translate emitTagged (equation.map swap) :=
  Reindex.translate_map realizesSwap equation

example : (Reindex.translate emit termination).map rename = Reindex.translate emitTagged (termination.map swap) :=
  Reindex.translate_map realizesSwap termination

example : (varying.map rename).run evalTagged .nil 3 = none := rfl

private theorem renamedReturns : (varying.map rename).run evalTagged .nil 4 = some (.cons 0 .nil) := rfl

example : (loop .one true).graph.Returns (sourceModel realized) .nil (0 : Word i1) := by
  have returns := (Reindex.translateProgram_returns_reduct (B := boundary)
    realizesSwap interpretsTagged (loop .one true) rfl .nil 0).mp ⟨4, renamedReturns⟩
  have agrees := compatible
  have same : (loop .one true).graph.Returns (reduct swap (sourceModel realized)) .nil (0 : Word i1) =
      (loop .one true).graph.Returns (sourceModel realized) .nil (0 : Word i1) := by
    congr 1
  exact same.mp returns

example : ¬ ((Reindex.translate emit termination).map rename).Holds evalTagged := by
  rw [Reindex.satisfaction_reduct realizesSwap interpretsTagged]
  change ¬ termination.val.Holds (reduct swap (sourceModel realized))
  rw [compatible]
  exact fun holds => cfDoesNotTerminate ((CF.Institution.satisfaction_induced realized termination).mpr holds)

example : ((Reindex.translate emit equation).map rename).Holds evalTagged := by
  rw [Reindex.satisfaction_reduct realizesSwap interpretsTagged]
  change equation.val.Holds (reduct swap (sourceModel realized))
  rw [compatible]
  exact (CF.Institution.satisfaction_induced realized equation).mp cfEquation

private def unrestrictedArrow : Reindex.Signature.unrestricted CF.TargetOp ⟶
    Reindex.Signature.unrestricted Tagged :=
  Reindex.Signature.Hom.unrestricted rename

-- In the unrestricted model, tagged subtraction always returns one.
private def asymmetricEval : Eval Tagged := fun
  | .tag (.original (.binary _ .subi)) => 1
  | op => evalTagged op

private def unrestrictedModel : Discrete (Reindex.Model (Reindex.Signature.unrestricted Tagged)) :=
  ⟨⟨asymmetricEval, trivial⟩⟩

example :
    (((Reindex.inst boundary).I.map unrestrictedArrow).mod.obj unrestrictedModel).as.val
      (.original (.binary i1 .addi)) (.cons 0 (.cons 0 .nil)) = 1 := rfl

example :
    (((Reindex.inst boundary).I.map unrestrictedArrow).sen (Reindex.translate emit equation)).Holds
        asymmetricEval ↔
      (Reindex.translate emit equation).Holds (Reindex.reduct rename asymmetricEval) :=
  ((Reindex.inst boundary).I.map unrestrictedArrow).sat unrestrictedModel (Reindex.translate emit equation)

private def untaggedEmission : Reindex.Emission := ⟨Over.mk (swap ≫ realize), CF.TargetOp, emit⟩
private def taggedEmission : Reindex.Emission := ⟨realized, Tagged, emitTagged⟩
private def emissionArrow : untaggedEmission ⟶ taggedEmission :=
  ⟨Over.homMk swap rfl, rename, realizesSwap⟩

private def taggedModel : Discrete (Reindex.Model taggedEmission.target) :=
  ⟨⟨evalTagged, interpretsTagged⟩⟩

private abbrev varyingComparison := Reindex.comorphism boundary

private def mappedEquation : Reindex.Sentence boundary Tagged :=
  ((Reindex.inst boundary).I.map (varyingComparison.Φ.map emissionArrow)).sen
    ((varyingComparison.ρ.app untaggedEmission).sen equation)

example : mappedEquation = (varyingComparison.ρ.app taggedEmission).sen (equation.map swap) :=
  congrArg (fun corridor => corridor.sen equation) (varyingComparison.ρ.naturality emissionArrow).symm

example : (match mappedEquation with
    | .equation lhs _ => fourth lhs.header
    | .terminates _ => none) = some ⟨[i1, i1], i1, .tag (.original (.binary i1 .subi))⟩ := rfl

example : (match mappedEquation with
    | .equation lhs _ => lhs.run taggedModel.as.val .nil 4
    | .terminates _ => none) = some (.cons 0 .nil) := rfl

example : mappedEquation.Holds taggedModel.as.val := by
  apply ((varyingComparison.ρ.app untaggedEmission ≫
    (Reindex.inst boundary).I.map (varyingComparison.Φ.map emissionArrow)).sat taggedModel equation).mpr
  change equation.val.Holds (reduct swap (sourceModel realized))
  rw [compatible]
  exact (CF.Institution.satisfaction_induced realized equation).mp cfEquation

end Varying

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution
