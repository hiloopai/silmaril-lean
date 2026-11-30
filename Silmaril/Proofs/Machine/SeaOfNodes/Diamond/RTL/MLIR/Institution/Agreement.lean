module

public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Institution.Defs

public section

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution.Proofs

open Silmaril.Machine.Lir (Word)
open Silmaril.SSA.SeaOfNodes.Diamond hiding Signature Model
open Silmaril.SSA.RVSDG.MLIR.Graph (toAssignment)
open Silmaril.MLIR.Institution (Assignment Term)
open Silmaril.MLIR.Institution.Return (mapBlock_denote)

private theorem reduct_op :
    @Silmaril.MLIR.Institution.Model.op true scopedSignature (targetModel.reduct transport) =
      @Silmaril.MLIR.Institution.Model.op true scopedSignature scopedModel := by
  funext a p op values regions
  cases op with
  | gamma => rfl
  | simple op =>
    cases op with
    | dispatch => rfl
    | pure op => cases op <;> rfl

theorem reduct_transport : targetModel.reduct transport = scopedModel :=
  congrArg (Silmaril.MLIR.Institution.Model.mk scopedModel.carrier) reduct_op

theorem transported_denote {sigs : List (List PortTy)} (g : WordDiamond sigs) (x y : Word) :
    (transported g (0 : Fin 1)).denote targetModel (toAssignment (entry x y)) =
      MLIR.denote RTL.model g (entry x y) := by
  refine (mapBlock_denote transport diamondIndex (MLIR.lower g)
    targetModel (toAssignment (entry x y)) (0 : Fin 1)).trans ?_
  exact congrArg (fun op => (MLIR.lower g (0 : Fin 1)).denote ⟨scopedModel.carrier, op⟩
    (toAssignment (entry x y))) reduct_op

theorem call_holds {State : Type} {sigs : List (List PortTy)} (g : WordDiamond sigs)
    (x y returned : Word) (initial final : State) :
    (call g x y returned initial final).Holds scopedModel ↔
      MLIR.denote RTL.model g (entry x y) = returned ∧ final = initial := by
  have arguments (env : Assignment scopedModel.carrier EmptyContext) :
      (fun i => (closedArgs x y i).denote scopedModel env) =
        toAssignment (entry x y) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
  refine and_congr ?_ Iff.rfl
  change (∀ env : Assignment scopedModel.carrier EmptyContext, ∀ i : Fin 1,
    ((MLIR.lower g i).subst (closedArgs x y)).denote scopedModel env =
      ((call g x y returned initial final).result.rhs i).denote scopedModel env) ↔
    MLIR.denote RTL.model g (entry x y) = returned
  constructor
  · intro h
    have atZero := h (fun j => j.elim0) 0
    rw [Term.denote_subst, arguments] at atZero
    exact atZero
  · intro h env i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [Term.denote_subst, arguments]
    exact h

theorem word_encode_eq (x y : Word) :
    LambdaSSA.encode RTL.model (sort := word) x = LambdaSSA.encode RTL.model (sort := word) y ↔
      y = x := by
  refine ⟨fun eq => ?_, fun eq => congrArg (LambdaSSA.encode RTL.model (sort := word)) eq.symm⟩
  exact (congrArg (fun (a : LambdaSSA.Atom RTL.model) => (a.2 : Word))
    (Silmaril.Isotope.Value.atom.inj eq)).symm

end Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution.Proofs
