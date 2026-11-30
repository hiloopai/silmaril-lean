module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex

/-! Naturality of typed Φ syntax and finite observations for admitted CF loops. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex

open CategoryTheory
open CF.Institution (Profile SourceSentence sourceModel)
open Diamond.Institution (reduct)
open SeaOfNodes.MLIR (Word sourceInputs)
open SeaOfNodes.MLIR.Lowering (OpcodeMap)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {B : Profile} {Op Op' : OpSignature}
variable {P Q : Diamond.Institution.Signature.{0, 0} Width}
variable {S T : CF.Institution.Signature}
variable {f : OpcodeHom Op Op'} {h : P ⟶ Q}
variable {emit : OpcodeMap P.op Op} {emit' : OpcodeMap Q.op Op'}

/-- The program square retains every checked Φ operand at its original occurrence. -/
theorem translateProgram_map (law : @Realizes Op Op' P Q f h emit emit')
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) :
    (translateProgram emit p oneLatch).map f = translateProgram emit' (p.map h) oneLatch :=
  Proofs.translateProgram_map law p oneLatch

/-- Translation and independent target relabelling commute for both sentence forms. -/
theorem translate_map (law : @Realizes Op Op' P Q f h emit emit') (s : SourceSentence B P) :
    (translate emit s).map f = translate emit' (s.map h) :=
  Proofs.translate_map law s

/-- Relabelling an arbitrary typed Φ program commutes with execution in the
pullback evaluator at every input and block fuel. -/
theorem Program.run_map (p : Program B Op) (f : OpcodeHom Op Op') (eval : Eval Op')
    (input : Env B.inputs) (fuel : Nat) :
    (p.map f).run eval input fuel = p.run (fun op args => eval (f op) args) input fuel :=
  Proofs.run_map f p eval input fuel

/-- For compatible primitives, the varying and fixed Φ runners agree at raw block fuel. -/
theorem translateProgram_run_eq {emit : OpcodeMap S.left.op Op} {eval : Eval Op}
    (agrees : Interprets S emit eval)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (fuel : Nat) :
    (translateProgram emit p oneLatch).run eval input fuel =
      (Institution.translateProgram S p oneLatch).rows.run input fuel :=
  Proofs.translateProgram_run_eq agrees p oneLatch input fuel

/-- A finite return of the independently relabelled Φ artifact is exactly a
finite return of the original loop in the reduct of the realized primitives. -/
theorem translateProgram_returns_reduct {h : P ⟶ T.left} {emit' : OpcodeMap T.left.op Op'}
    {eval : Eval Op'} (law : @Realizes Op Op' P T.left f h emit emit') (agrees : Interprets T emit' eval)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    ((translateProgram emit p oneLatch).map f).Returns eval input value ↔
      p.graph.Returns (reduct h (sourceModel T)) (sourceInputs input) value :=
  Proofs.translateProgram_returns_reduct law agrees p oneLatch input value

/-- The relabelled checked Φ sentence agrees with the native sentence in the
compatible primitive reduct, with independent finite witnesses for each return. -/
theorem satisfaction_reduct {h : P ⟶ T.left} {emit' : OpcodeMap T.left.op Op'}
    {eval : Eval Op'} (law : @Realizes Op Op' P T.left f h emit emit') (agrees : Interprets T emit' eval)
    (s : SourceSentence B P) :
    ((translate emit s).map f).Holds eval ↔ s.val.Holds (reduct h (sourceModel T)) :=
  Proofs.satisfaction_reduct law agrees s

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex
