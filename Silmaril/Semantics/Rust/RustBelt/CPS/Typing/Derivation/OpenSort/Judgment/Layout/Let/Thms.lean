module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutLet
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Open layout F-let at the exact extraction premise of frozen
[`type_let`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L130-139).
The frame, lifetime and continuation contexts retain their caller
interpretations while the instruction output sees the value actually returned. -/
theorem layout_let_extract (instr : LayoutInstructionJudgment Γ) (tail : LetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ)
    (checked : instr.Valid GF) (body : (tail.layoutJudgment instr C frame).Valid GF)
    (extract : ∀ env : Env GF Γ,
      TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
        (instr.input.interp env) (input.interp env) (frame.interp env)) :
    (instr.letBody tail C input).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_let_extract instr tail C input frame checked body extract

/-- Layout F-let with exact source extraction and an ordered residual frame. -/
theorem layout_let (instr : LayoutInstructionJudgment Γ) (tail : LetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ)
    (checked : instr.Valid GF) (body : (tail.layoutJudgment instr C frame).Valid GF)
    (extract : input.Perm (instr.input ++ frame)) :
    (instr.letBody tail C input).Valid GF :=
  layout_let_extract instr tail C input frame checked body fun env =>
    tctx_extract_ctx_perm _ _ (by
      simpa only [LayoutResources.interp, List.map_append] using extract.map (LayoutResource.interp env))

/-- Layout F-let at one valuation, with the real instruction result
extending the tail valuation. -/
theorem layout_let_captures_extract_at (instr : LayoutInstructionJudgment Γ) (tail : LayoutLetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ) (code : LayoutCode (.val :: Γ))
    (env : Env GF Γ) (checked : ⊢ instr.at env)
    (body : ∀ result, ⊢ (instr.tailJudgment C frame code).at (env.extend (s := .val) result))
    (tailCode : ∀ result, code.interp (env.extend (s := .val) result) =
      (tail.resolve env).code.interp (env.extend (s := .val) result))
    (extract : TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
      (instr.input.interp env) (input.interp env) (frame.interp env)) :
    ⊢ (instr.letLayoutBody tail C input).at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_let_captures_extract_at
    instr tail C input frame code env checked body tailCode extract

/-- Layout F-let with lexical captures and the frozen extraction premise. -/
theorem layout_let_captures_extract (instr : LayoutInstructionJudgment Γ) (tail : LayoutLetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ) (code : LayoutCode (.val :: Γ))
    (checked : instr.Valid GF) (body : (instr.tailJudgment C frame code).Valid GF)
    (tailCode : ∀ (env : Env GF Γ) result, code.interp (env.extend (s := .val) result) =
      (tail.resolve env).code.interp (env.extend (s := .val) result))
    (extract : ∀ env : Env GF Γ,
      TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
        (instr.input.interp env) (input.interp env) (frame.interp env)) :
    (instr.letLayoutBody tail C input).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_let_captures_extract
    instr tail C input frame code checked body tailCode extract

/-- Layout F-let with lexical value and width captures. The body is checked
in the result scope and its elaboration agrees with plugging that value
into the runtime binder. Width captures are resolved in the caller scope. -/
theorem layout_let_captures (instr : LayoutInstructionJudgment Γ) (tail : LayoutLetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ) (code : LayoutCode (.val :: Γ))
    (checked : instr.Valid GF) (body : (instr.tailJudgment C frame code).Valid GF)
    (tailCode : ∀ (env : Env GF Γ) result, code.interp (env.extend (s := .val) result) =
      (tail.resolve env).code.interp (env.extend (s := .val) result))
    (extract : input.Perm (instr.input ++ frame)) :
    (instr.letLayoutBody tail C input).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_let_captures
    instr tail C input frame code checked body tailCode extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
