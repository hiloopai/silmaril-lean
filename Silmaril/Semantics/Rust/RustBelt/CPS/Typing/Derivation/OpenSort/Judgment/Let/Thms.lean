module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLet
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

/-- Closing the tail in the extended sort environment agrees with
substituting the actual returned value into the lexically closed body. -/
theorem LetTail.interp_result (tail : LetTail Γ) (env : Env GF Γ) (result : Value) :
    tail.code.interp (env.extend (s := .val) result) =
      Expr.substBinder tail.binder result.toExpr (tail.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.let_tail_result tail env result

/-- Frozen [type_let](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L130-139)
with the exact semantics of resource extraction. Both typing premises
are uniform in the mixed-sort valuation. The caller's residual context
is reinterpreted under weakening while the output sees the actual result. -/
theorem let_result_extract (instr : InstructionJudgment Γ) (tail : LetTail Γ)
    (C : Continuations Γ) (input frame : Resources Γ)
    (checked : instr.Valid GF) (body : (tail.judgment instr C frame).Valid GF)
    (extract : ∀ env : Env GF Γ, TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
      (instr.input.interp env) (input.interp env) (frame.interp env)) :
    (instr.letBody tail C input).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.let_result_extract instr tail C input frame checked body extract

/-- Printed [F-let](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=11) and
frozen [type_let'](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L111-123).
The instruction's resources are followed by an untouched frame. -/
theorem let_result (instr : InstructionJudgment Γ) (tail : LetTail Γ)
    (C : Continuations Γ) (frame : Resources Γ)
    (checked : instr.Valid GF) (body : (tail.judgment instr C frame).Valid GF) :
    (instr.letBody tail C (instr.input ++ frame)).Valid GF :=
  let_result_extract instr tail C (instr.input ++ frame) frame checked body fun env =>
    (Resources.interp_append instr.input frame env).symm ▸ tctx_extract_ctx_perm _ _ (.refl _)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
