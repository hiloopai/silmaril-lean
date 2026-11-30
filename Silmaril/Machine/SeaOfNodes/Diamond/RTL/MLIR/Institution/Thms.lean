module

public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Institution.Defs
import Silmaril.Proofs.Machine.SeaOfNodes.Diamond.RTL.MLIR.Institution.Agreement

public section

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution

open Silmaril.Machine.Lir (Memory Word)
open Silmaril.SSA.SeaOfNodes.Diamond hiding Signature Model
open Silmaril.SSA.RVSDG.MLIR.Graph (toAssignment)
open Silmaril.MLIR.Institution.Return (classic)
open Silmaril.Isotope.LambdaSSA.Semantics
open CategoryTheory Silmaril.Logic.Institution

variable {sigs : List (List PortTy)}

/-- An ordinary scalar sort lies outside the image of the diamond's sort map. -/
theorem transport_misses_scalar (w : Silmaril.MLIR.Arith.Width) (s : scopedSignature.Ty) :
    transport.sort s ≠ (Sum.inr w : target.Ty) := Sum.inl_ne_inr

/-- The concrete target model restricts to the checked scoped word model. -/
theorem reduct_transport : targetModel.reduct transport = scopedModel :=
  Proofs.reduct_transport

theorem transported_denote (g : WordDiamond sigs) (x y : Word) :
    (transported g (0 : Fin 1)).denote targetModel (toAssignment (entry x y)) =
      MLIR.denote RTL.model g (entry x y) :=
  Proofs.transported_denote g x y

/-- Satisfaction of the sentence sent through the institution corridor is the observed
word return and the ambient frame condition. -/
theorem sent_call_holds {State : Type} (g : WordDiamond sigs) (x y returned : Word)
    (initial final : State) :
    (classic State).Sat target (Discrete.mk targetModel)
      ((classic State).Sen.map transport (call g x y returned initial final)) ↔
      MLIR.denote RTL.model g (entry x y) = returned ∧ final = initial := by
  change ((call g x y returned initial final).map transport).Holds targetModel ↔ _
  rw [Silmaril.MLIR.Institution.Return.satisfaction, reduct_transport]
  exact Proofs.call_holds g x y returned initial final

theorem rtl_returns_iff_sat (g : WordDiamond sigs) (x y returned : Word)
    (initial final : Memory) :
    (lower g).oracle 0 [x, y] initial [returned] final ↔
      (classic Memory).Sat target (Discrete.mk targetModel)
        ((classic Memory).Sen.map transport (call g x y returned initial final)) := by
  rw [sent_call_holds, lower_returns_iff_mlir]
  exact and_congr ⟨fun h => (List.cons.inj h).1.symm,
    fun h => congrArg (fun w => [w]) h.symm⟩ Iff.rfl

theorem lambdaSSA_returns_iff_sat {State : Type} (g : WordDiamond sigs) (x y returned : Word)
    (initial final : State) :
    Region.Eval (LambdaSSA.instruction RTL.model) (LambdaSSA.inputEnv RTL.model (entry x y))
      (LambdaSSA.lower g) initial 0 (LambdaSSA.encode RTL.model (sort := word) returned) final ↔
      (classic State).Sat target (Discrete.mk targetModel)
        ((classic State).Sen.map transport (call g x y returned initial final)) := by
  rw [sent_call_holds, lower_lambdaSSA_eval_iff_mlir]
  exact ⟨fun h => ⟨(Proofs.word_encode_eq _ _).mp h.2.1, h.2.2⟩,
    fun h => ⟨rfl, (Proofs.word_encode_eq _ _).mpr h.1, h.2⟩⟩

end Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution
