module

public import Silmaril.Calculi.MLIRSSA.Institution.Thms
public import Silmaril.SSA.MLIR.Institution.Arith.Defs

/-! Regression checks for single-result arithmetic and distinct result positions. -/

namespace Silmaril.MLIRSSA.Checks

open MLIR.Institution

private abbrev i8 : MLIR.Arith.Width := ⟨8, by decide⟩

private abbrev binary : Profile (⟨2, 1, ()⟩ : OpArity false) MLIR.Arith.Width :=
  ⟨fun _ => i8, fun _ => i8, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩

private def add : Block (core.obj Arith.signature) binary.operand binary.result :=
  fun i => Term.app (S := core.obj Arith.signature) (p := binary)
    (Arith.Op.binary i8 .addi) Term.var (fun r => Fin.elim0 r) i

/-- The real unflagged arith.addi wraps modulo 256. -/
example : exits (restrict Arith.model) binary.operand (region add)
    (fun _ => 200#8) 0 (.atom ⟨i8, 144#8⟩) :=
  (region_eval_iff _ add _ 0 _).2 ⟨rfl, rfl⟩

private abbrev types : Fin 3 → MLIR.Arith.Width :=
  Fin.cases i8 (Fin.cases ⟨1, by decide⟩ (fun _ => i8))

private abbrev profile : Profile (⟨0, 3, ()⟩ : OpArity false) MLIR.Arith.Width :=
  ⟨Fin.elim0, types, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩

private inductive Producer : {a : OpArity false} → Profile a MLIR.Arith.Width → Type
  | three : Producer profile

private abbrev dialect : MLIR.Institution.Signature false := ⟨MLIR.Arith.Width, Producer⟩

private noncomputable def model : Model dialect where
  carrier w := BitVec w.val
  op | .three, _, _ => Fin.cases 3#8 (Fin.cases 1#1 (fun _ => 4#8))

private def yieldThree : Block dialect profile.operand profile.result :=
  fun i => Term.app (S := dialect) (p := profile) Producer.three
    (fun j => Fin.elim0 j) (fun r => Fin.elim0 r) i

example : exits model profile.operand (region yieldThree) (fun i => Fin.elim0 i) 0
    (.pair (.atom ⟨i8, 3#8⟩) (.pair (.atom ⟨⟨1, by decide⟩, 1#1⟩) (.atom ⟨i8, 4#8⟩))) :=
  (region_eval_iff _ yieldThree _ 0 _).2 ⟨rfl, rfl⟩

example : (yieldThree 0).denote model (fun i => Fin.elim0 i) ≠
    (yieldThree 2).denote model (fun i => Fin.elim0 i) := by
  change 3#8 ≠ 4#8
  decide

example (e : Backend.lambdaSSA.Sentence dialect) :
    Backend.lambdaSSA.sentences dialect ((Backend.lambdaSSA.sentences dialect).symm e) = e :=
  Equiv.apply_symm_apply _ _

end Silmaril.MLIRSSA.Checks
