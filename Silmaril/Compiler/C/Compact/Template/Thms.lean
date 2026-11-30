module

public import Silmaril.Compiler.C.Compact.Template.Defs
import Silmaril.Proofs.Compiler.C.CompactTemplate

public section
namespace Silmaril.Compiler.C.Compact.Template

open Silmaril.Compiler.C

/-- Agreement of two checked instantiations on related stores. The premises
cover only fixed expressions, individual hole fills and the effect of pushing
a local. The conclusion relates returns, fallthrough, final stores and stops. -/
theorem Program.run_agrees {state : Entry → Entry → Prop} {program : Program} {left right : Filling}
    {lhs rhs : Flow.Body Unit Compact.Expr}
    (checkedLeft : program.instantiate left = .ok lhs)
    (checkedRight : program.instantiate right = .ok rhs)
    (push : ∀ ⦃src dst⦄, state src dst → ∀ value, state (src.push value) (dst.push value))
    (localAgreement : program.Agrees state left right) :
    Flow.Step.Agrees state Eq (Flow.Control.Rel Eq)
      (lhs.run flowSemantics) (rhs.run flowSemantics) :=
  Proofs.Compiler.C.CompactTemplate.run_agrees checkedLeft checkedRight push localAgreement

/-- For every checked filling, a clean evaluation of hole 0 within the given
bounds and fallthrough of hole 1 establish a defined return with the doubled
value. The initial entry contains exactly one representable signed int. -/
theorem doubling_run {filling : Filling} {body : Flow.Body Unit Compact.Expr}
    {entry : Entry} {value : Int} (checked : doubling.instantiate filling = .ok body)
    (entryOK : doubling.admitsEntry entry = true)
    (eval : (Filling.expr filling ⟨0⟩).eval (readSlot entry) = .ok value)
    (lo : -1073741824 ≤ value) (hi : value ≤ 1073741823)
    (continues : (Filling.stmt filling ⟨1⟩).run flowSemantics (entry.push (value + value)) =
      .ok (.next, entry.push (value + value))) :
    body.run flowSemantics entry = .ok (.returned (value + value), entry.push (value + value)) :=
  Proofs.Compiler.C.CompactTemplate.doubling_run checked entryOK eval lo hi continues

end Silmaril.Compiler.C.Compact.Template
