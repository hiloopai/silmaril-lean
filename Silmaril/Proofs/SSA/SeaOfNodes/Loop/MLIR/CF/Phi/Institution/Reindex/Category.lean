module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Category.Defs
import Silmaril.SSA.SeaOfNodes.Diamond.Institution.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Proofs

open CategoryTheory
open CF.Institution (Profile sourceModel)
open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.Pure (Code Eval OpSignature)

variable {B : Profile} {Op Op' Op'' : OpSignature}
variable {Term : List Width → Type} {Γ : List Width}

private theorem mapCode_id (code : Code Op Term Γ) : mapCode (fun op => op) code = code := by
  induction code with
  | terminator => rfl
  | letOp _ _ _ ih => exact congrArg (Code.letOp _ _) ih

private theorem mapCode_comp (f : OpcodeHom Op Op') (g : OpcodeHom Op' Op'') (code : Code Op Term Γ) :
    mapCode (fun op => g (f op)) code = mapCode g (mapCode f code) := by
  induction code with
  | terminator => rfl
  | letOp _ _ _ ih => exact congrArg (Code.letOp _ _) ih

private theorem program_map_id (p : Program B Op) : p.map (fun op => op) = p := by
  cases p
  simp only [Program.map, mapCode_id]

private theorem program_map_comp (f : OpcodeHom Op Op') (g : OpcodeHom Op' Op'') (p : Program B Op) :
    p.map (fun op => g (f op)) = (p.map f).map g := by
  simp only [Program.map, mapCode_comp]

theorem sentence_map_id (s : Sentence B Op) : s.map (fun op => op) = s := by
  cases s <;> simp only [Sentence.map, program_map_id]

theorem sentence_map_comp (f : OpcodeHom Op Op') (g : OpcodeHom Op' Op'') (s : Sentence B Op) :
    s.map (fun op => g (f op)) = (s.map f).map g := by
  cases s <;> simp only [Sentence.map, program_map_comp]

theorem satisfaction (f : OpcodeHom Op Op') (eval : Eval Op') (s : Sentence B Op) :
    (s.map f).Holds eval ↔ s.Holds (reduct f eval) := by
  have returns (p : Program B Op) (input) (value) :
      (p.map f).Returns eval input value ↔ p.Returns (reduct f eval) input value :=
    exists_congr fun fuel => by
      rw [p.run_map]
      rfl
  cases s with
  | equation lhs rhs =>
    exact forall_congr' fun input => forall_congr' fun value =>
      iff_congr (returns lhs input value) (returns rhs input value)
  | terminates p => exact forall_congr' fun input => exists_congr fun value => returns p input value

theorem interprets_reduct {A C : Emission} (f : A ⟶ C) {eval : Eval C.op}
    (agrees : Interprets C.source C.emit eval) : Interprets A.source A.emit (reduct f.opcode eval) := by
  intro ins out op args
  have commute : f.source.left ≫ C.source.hom = A.source.hom := Over.w f.source
  calc
    eval (f.opcode (A.emit op)) args = eval (C.emit (f.source.left.opcode op)) args :=
      congrArg (fun sym => eval sym args) (f.realizes op)
    _ = evalOp (opcode (C.source.hom.opcode (f.source.left.opcode op))) args :=
      agrees (f.source.left.opcode op) args
    _ = evalOp (opcode (A.source.hom.opcode op)) args :=
      congrArg (fun h => evalOp (opcode (h.opcode op)) args) commute

theorem satisfaction_translation {A : Emission} (m : Model A.target)
    (s : CF.Institution.SourceSentence B A.source.left) :
    (translate A.emit s).Holds m.val ↔ s.val.Holds (sourceModel A.source) := by
  have holds := satisfaction_reduct (Op := A.op) (Op' := A.op) (T := A.source)
    (f := fun op => op) (h := 𝟙 A.source.left) (emit := A.emit) (emit' := A.emit)
    (eval := m.val) (law := fun _ => rfl) m.property s
  rw [sentence_map_id, Diamond.Institution.reduct_id] at holds
  exact holds

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Proofs
