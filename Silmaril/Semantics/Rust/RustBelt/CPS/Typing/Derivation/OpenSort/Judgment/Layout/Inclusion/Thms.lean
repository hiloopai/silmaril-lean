module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutInclusion
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutInclusionSubst

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem LayoutIncl.interp {T U : LayoutResources Γ} (derivation : LayoutIncl E L T U) (env : Env GF Γ) :
    TypeCtxIncl (E.interp env) (L.interp env) (T.interp env) (U.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_incl_interp derivation env

theorem LayoutExtract.interp {input T rest : LayoutResources Γ}
    (derivation : LayoutExtract E L input T rest) (env : Env GF Γ) :
    TypeCtxExtractCtx (E.interp env) (L.interp env) (input.interp env) (T.interp env) (rest.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_extract_interp derivation env

theorem LayoutIncl.subst {T U : LayoutResources Γ} (derivation : LayoutIncl E L T U)
    (σ : Substitution Γ Δ) :
    LayoutIncl (E.replace σ) (L.replace σ) (T.subst σ) (U.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_incl_subst derivation σ

theorem LayoutExtract.subst {input T rest : LayoutResources Γ}
    (derivation : LayoutExtract E L input T rest) (σ : Substitution Γ Δ) :
    LayoutExtract (E.replace σ) (L.replace σ) (input.subst σ) (T.subst σ) (rest.subst σ) := by
  have checked := LayoutIncl.subst derivation σ
  simpa only [LayoutExtract, LayoutResources.subst, List.map_append] using checked

/-- Interpret an inclusion after substituting the whole mixed context. -/
theorem LayoutIncl.interp_subst {T U : LayoutResources Γ} (derivation : LayoutIncl E L T U)
    (σ : Substitution Γ Δ) (env : Env GF Δ) :
    TypeCtxIncl ((E.replace σ).interp env) ((L.replace σ).interp env)
      ((T.subst σ).interp env) ((U.subst σ).interp env) := by
  simpa only [Edges.interp_subst, LocalLifetimes.interp_subst, LayoutResources.interp_subst] using
    derivation.interp (σ.environment env)

theorem LayoutExtract.interp_subst {input T rest : LayoutResources Γ}
    (derivation : LayoutExtract E L input T rest) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    TypeCtxExtractCtx ((E.replace σ).interp env) ((L.replace σ).interp env)
      ((input.subst σ).interp env) ((T.subst σ).interp env) ((rest.subst σ).interp env) := by
  simpa only [Edges.interp_subst, LocalLifetimes.interp_subst, LayoutResources.interp_subst] using
    derivation.interp (σ.environment env)

/-- Frozen [`tctx_extract_hasty_here`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L241-245). -/
theorem LayoutExtract.hasty_here {p : LayoutPath Γ} {a b : LayoutType Γ} {source target : LayoutResource Γ}
    (sourceEntry : LayoutHasty p a source) (targetEntry : LayoutHasty p b target) (sub : LayoutSubtype E L a b)
    (rest : LayoutResources Γ) : LayoutExtract E L [target] (source :: rest) rest :=
  LayoutIncl.frameRight rest (.subtype sourceEntry targetEntry sub)

/-- Frozen [`tctx_extract_hasty_here_copy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L233-240).
Copy the source and convert the extracted entry, retaining the original
entry at its source type in the residual context. -/
theorem LayoutExtract.hasty_here_copy {p : LayoutPath Γ} {a b : LayoutType Γ} {source target : LayoutResource Γ}
    (sourceEntry : LayoutHasty p a source) (targetEntry : LayoutHasty p b target) (copy : LayoutCopy a)
    (sub : LayoutSubtype E L a b) (rest : LayoutResources Γ) :
    LayoutExtract E L [target] (source :: rest) (source :: rest) :=
  LayoutIncl.trans (.frameRight rest (.copy sourceEntry copy))
    (.frameRight (source :: rest) (.subtype sourceEntry targetEntry sub))

/-- Transfer an owning argument while keeping its allocation mode and
the caller's remaining entries. -/
theorem LayoutExtract.owning_here {p : LayoutPath Γ} {mode : LayoutOwnerMode Γ}
    {a b : Ty Γ} {source target : LayoutResource Γ}
    (sourceOwner : LayoutOwnedAt p mode a source) (targetOwner : LayoutOwnedAt p mode b target)
    (sub : LayoutPointeeSubtype E L a b) (rest : LayoutResources Γ) :
    LayoutExtract E L [target] (source :: rest) rest :=
  LayoutIncl.frameRight rest (.owningSubtype sourceOwner targetOwner sub)

theorem LayoutExtract.box_here (path : LayoutPath Γ) {a b : Ty Γ}
    (sub : LayoutPointeeSubtype E L a b) (rest : LayoutResources Γ) :
    LayoutExtract E L [path.hasty (.box b)] (path.hasty (.box a) :: rest) rest :=
  LayoutExtract.owning_here (.box path a) (.box path b) sub rest

/-- Skip a caller entry without moving its position in the residual context. -/
theorem LayoutExtract.further {entry x : LayoutResource Γ} {T rest : LayoutResources Γ}
    (extract : LayoutExtract E L [entry] T rest) : LayoutExtract E L [entry] (x :: T) (x :: rest) :=
  LayoutIncl.trans (.frameLeft [x] extract) (.perm (.swap entry x rest))

/-- Extract the next argument from the previous argument's residual context. -/
theorem LayoutExtract.cons {entry : LayoutResource Γ} {input T middle rest : LayoutResources Γ}
    (head : LayoutExtract E L [entry] T middle) (tail : LayoutExtract E L input middle rest) :
    LayoutExtract E L (entry :: input) T rest :=
  LayoutIncl.trans head (.frameLeft [entry] tail)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
