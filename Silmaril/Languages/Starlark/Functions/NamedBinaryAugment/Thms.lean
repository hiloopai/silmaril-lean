module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Lists.BinaryConcat.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.NamedBinaryAugment

public section

namespace Silmaril.Languages.Starlark.Functions.NamedBinaryAugment

open Lists (State Outcome)
open Lists.Iteration (Flow)

/-- After both operands arrive, the lexical continuation uses the independent
byte join. The only change on success is the lexical write; a join error
keeps the complete RHS state and does not write. -/
theorem finish_iff (target : Binding) (left right : Array UInt8) (reached : State) (out : Outcome Flow) :
    finishNameAugment true .add target (.bytes left) (.ok (.bytes right) reached) = out ↔
      ∃ result, Lists.BinaryConcat.Joins reached left right result ∧
        (result.resume fun joined next => .ok .next (next.write target joined)) = out :=
  Proofs.Languages.Starlark.Functions.NamedBinaryAugment.finish_iff target left right reached out

/-- The native rule uses the old binding from before the RHS, even when
observations made during the RHS affect the reached state. -/
theorem exec_iff {program : Program} {available : List DeclarationId}
    {target : Binding} {rhs : Lowering.Expr} {initial loaded reached : State} {left right : Array UInt8}
    (read : initial.read (.bound target) = .ok (.bytes left) loaded)
    (ran : Lowering.denoteExpr program available rhs loaded = .ok (.bytes right) reached) (out : Outcome Flow) :
    Exec program available initial (.augmentNameExpr .add target rhs) out ↔
      ∃ result, Lists.BinaryConcat.Joins reached left right result ∧
        (result.resume fun joined next => .ok .next (next.write target joined)) = out := by
  rw [Lowering.exec_augmentNameExpr_iff_denoteExpr, read]
  change finishNameAugment true .add target (.bytes left) (Lowering.denoteExpr program available rhs loaded) = out ↔ _
  rw [ran, finish_iff]

/-- A failed old-binding read never evaluates the RHS. -/
theorem exec_read_error {program : Program} {available : List DeclarationId}
    {target : Binding} {rhs : Lowering.Expr} {initial reached : State} {error : Lists.Error}
    (read : initial.read (.bound target) = .error error reached) :
    Exec program available initial (.augmentNameExpr .add target rhs) (.error error reached) :=
  .augmentNameExprReadError read

/-- A failed RHS keeps its reached state without joining or writing. -/
theorem exec_rhs_error {program : Program} {available : List DeclarationId}
    {target : Binding} {rhs : Lowering.Expr} {initial loaded reached : State}
    {left : Array UInt8} {error : Lists.Error}
    (read : initial.read (.bound target) = .ok (.bytes left) loaded)
    (ran : ExecExpr program available loaded rhs (.error error reached)) :
    Exec program available initial (.augmentNameExpr .add target rhs) (.error error reached) :=
  .augmentNameExpr read ran .rhsFault

end Silmaril.Languages.Starlark.Functions.NamedBinaryAugment
