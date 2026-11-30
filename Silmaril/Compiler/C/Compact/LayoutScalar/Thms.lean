module

public import Silmaril.Compiler.C.Compact.LayoutScalar.Defs
import Silmaril.Proofs.Compiler.C.CompactLayoutScalar.ReadCast

public section
namespace Silmaril.Compiler.C.Compact.LayoutScalar

open Silmaril.Compiler.C

theorem signedIntRange {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    Scalar.IntType.int.inRange n = true :=
  Proofs.Compiler.C.CompactLayoutScalar.signedIntRange fits

theorem memberEntry {view : Layout.Projection} {base : Nat} {n : Int}
    {src : Layout.State} {dst : ProjectedState} (related : EntryRel view base n src dst) :
    Layout.locateMember src view.ref view.field = .ok (⟨view.ref, view.field, view.member⟩, some n) ∧
    (base + view.member.offset) % view.member.ty.width = 0 ∧
    base + view.member.offset + view.member.ty.width ≤ base + view.ref.shape.size :=
  Proofs.Compiler.C.CompactLayoutScalar.memberEntry related

theorem read_agrees (view : Layout.Projection) (base : Nat) (n : Int) :
    Flow.Step.Agrees (EntryRel view base n) Eq (FieldReadRel n) (readLayout view) (readProjected view) :=
  Proofs.Compiler.C.CompactLayoutScalar.read_agrees view base n

theorem resume_agrees (view : Layout.Projection) (base : Nat) (n : Int)
    (target : Scalar.IntType) (code : Scalar.ErasedExpr) {lhs rhs : Layout.Value}
    (same : FieldReadRel n lhs rhs) :
    Flow.Step.Agrees (EntryRel view base n) Eq Eq (resume target code lhs)
      (resumeProjected target code rhs) :=
  Proofs.Compiler.C.CompactLayoutScalar.resume_agrees view base n target code same

theorem run_readonly {view : Layout.Projection} {target : Scalar.IntType} {code : Scalar.ErasedExpr}
    {src updated : Layout.State} {result : Scalar.Value}
    (ran : run view target code src = .ok (result, updated)) : updated = src :=
  Proofs.Compiler.C.CompactLayoutScalar.run_readonly ran

theorem run_agrees (view : Layout.Projection) (base : Nat) (n : Int)
    (target : Scalar.IntType) (code : Scalar.ErasedExpr) :
    Flow.Step.Agrees (EntryRel view base n) Eq Eq (run view target code)
      (runProjected view target code) :=
  Proofs.Compiler.C.CompactLayoutScalar.run_agrees view base n target code

end Silmaril.Compiler.C.Compact.LayoutScalar
