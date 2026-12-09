module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortOwnedSumCase
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

/-- The layout demand denotes the exact three frozen owned entries,
including each slice's original allocation denominator. -/
theorem SumCaseSite.owned_layout_interp (site : SumCaseSite Γ) (p : Path Γ)
    (allocation : LayoutWidth Γ) (payload : Ty Γ) (frame : LayoutResources Γ) (env : Env GF Γ) :
    (ownedSumLayout p allocation site.sumType payload ++ frame).interp env =
      ownedSumParts (p.interp env) (allocation.interp env)
        (site.arms.map fun arm => (arm.1.interp env).ty) (payload.interp env).ty (frame.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.owned_sum_layout_interp site p allocation payload frame env

/-- Open [F-case-own](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12)
at the exact hasty extraction premise of frozen
[`type_case_own`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L47-55).
The branch layout is evaluated in the same valuation as the scrutinee. -/
theorem case_owned_extract (site : SumCaseSite Γ) (allocation : LayoutWidth Γ)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : LayoutContinuations Γ} {T frame : LayoutResources Γ}
    (take : ∀ env : Env GF Γ, TypeCtxIncl (E.interp env) (L.interp env) (T.interp env)
      (LayoutResources.interp env (site.ownedWhole allocation :: frame)))
    (arms : site.OwnedArmsValid allocation E L C frame GF) :
    (LayoutBodyJudgment.mk E L C T (.plain site.code)).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.case_owned_extract site allocation take arms

/-- Exact-path and exact-type extraction by a source context permutation. -/
theorem case_owned (site : SumCaseSite Γ) (allocation : LayoutWidth Γ)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : LayoutContinuations Γ} {T frame : LayoutResources Γ}
    (take : T.Perm (site.ownedWhole allocation :: frame))
    (arms : site.OwnedArmsValid allocation E L C frame GF) :
    (LayoutBodyJudgment.mk E L C T (.plain site.code)).Valid GF :=
  case_owned_extract site allocation
    (fun env => tctx_incl_perm _ _ (take.map (LayoutResource.interp env))) arms

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
