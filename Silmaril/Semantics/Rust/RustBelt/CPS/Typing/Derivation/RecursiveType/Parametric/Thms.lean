module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Parametric.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveType

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
variable {α β γ : Type} {arity : Nat}

theorem mapLifetime_guarded (f : α → β) {body : ParametricRecursiveBody α arity} (guard : body.Guarded) :
    (body.mapLifetime f).Guarded :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.map_lifetime_guarded f guard

theorem mapLifetime_comp (f : α → β) (g : β → γ) (body : ParametricRecursiveBody α arity) :
    (body.mapLifetime f).mapLifetime g = body.mapLifetime (g ∘ f) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.map_lifetime_comp f g body

theorem requirements_map {α β : Type} {arity : Nat} (f : α → β)
    (parameters : Fin arity → RecursiveBody.Requirements α) (self : RecursiveBody.Requirements α) (body : ParametricRecursiveBody α arity) :
    (body.requirements parameters self).map f = (body.mapLifetime f).requirements (fun i => (parameters i).map f) (self.map f) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.requirements_map f parameters self body

theorem fixed_requirements_map {α β : Type} {arity : Nat} (f : α → β)
    (parameters : Fin arity → RecursiveBody.Requirements α) (body : ParametricRecursiveBody α arity) :
    (body.fixedRequirements parameters).map f =
      (body.mapLifetime f).fixedRequirements (fun i => (parameters i).map f) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.fixed_requirements_map f parameters body

theorem interp_width (body : ParametricRecursiveBody Lft arity)
    (parameters : Fin arity → PackedType GF) (self : PackedType GF) :
    (interp parameters self body).size = body.width (fun i => (parameters i).size) self.size :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.interp_width body parameters self

theorem interp_nonexpansive (body : ParametricRecursiveBody Lft arity)
    (parameters : Fin arity → PackedType GF) : TypeNonExpansive (fun self => interp parameters self body) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.interp_nonexpansive body parameters

/-- Once the parameters are chosen, guarding the distinguished self slot
gives the mixed-index contractiveness of frozen `type.v:261–325`. -/
theorem interp_contractive {body : ParametricRecursiveBody Lft arity} (guard : body.Guarded)
    (parameters : Fin arity → PackedType GF) : TypeContractive (fun self => interp parameters self body) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.interp_contractive guard parameters

/-- The frozen two-step fixed points agree when the body interpretations
agree at every interpretation of the bound self. -/
theorem fixpoint_coherent (source target : PackedType GF → PackedType GF)
    (sourceGuard : TypeContractive source) (targetGuard : TypeContractive target)
    (same : ∀ self, source self = target self) :
    type_fixpoint source sourceGuard = type_fixpoint target targetGuard :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody.fixpoint_coherent
    source target sourceGuard targetGuard same

/-- Frozen [`type_fixpoint`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L10-38)
with a structurally checked body and arbitrary interpreted parameters. -/
noncomputable def fixed (body : ParametricRecursiveBody Lft arity) (guard : body.Guarded)
    (parameters : Fin arity → PackedType GF) : PackedType GF :=
  type_fixpoint (fun self => interp parameters self body) (interp_contractive guard parameters)

theorem fixed_unfold (body : ParametricRecursiveBody Lft arity) (guard : body.Guarded)
    (parameters : Fin arity → PackedType GF) :
    body.fixed guard parameters = interp parameters (body.fixed guard parameters) body :=
  type_fixpoint_unfold _ (interp_contractive guard parameters)

theorem fixed_width (body : ParametricRecursiveBody Lft arity) (guard : body.Guarded)
    (parameters : Fin arity → PackedType GF) :
    (body.fixed guard parameters).size = body.width (fun i => (parameters i).size) 1 :=
  (congrArg PackedType.size (fixed_unfold body guard parameters)).trans <|
    ((interp_contractive guard parameters) 0 (a := body.fixed guard parameters) (b := boolPacked) trivial).1.trans
      (interp_width body parameters boolPacked)

noncomputable def fixedWf (body : ParametricRecursiveBody Lft arity) (guard : body.Guarded)
    {parameters : Fin arity → PackedType GF} (wf : ∀ i, TyWf (parameters i)) :
    TyWf (body.fixed guard parameters) :=
  type_fixpoint_wf _ (interp_contractive guard parameters) (fun _ => body.interpWf wf)

theorem fixed_wf_requirements (body : ParametricRecursiveBody Lft arity) (guard : body.Guarded)
    {parameters : Fin arity → PackedType GF} (wf : ∀ i, TyWf (parameters i)) :
    let req := body.fixedRequirements (fun i => ⟨(wf i).lfts, (wf i).wfE⟩)
    (body.fixedWf guard wf).lfts = req.lifetimes ∧ (body.fixedWf guard wf).wfE = req.external :=
  ⟨rfl, rfl⟩

theorem fixed_unfold_eqtype (E : ExternalCtx) (L : LocalCtx)
    (body : ParametricRecursiveBody Lft arity) (guard : body.Guarded) (parameters : Fin arity → PackedType GF) :
    eqtype E L (body.fixed guard parameters) (interp parameters (body.fixed guard parameters) body) :=
  fixpoint_unfold_eqtype E L _ (interp_contractive guard parameters)

theorem fixed_data (body : RecursiveBody) (guard : body.Guarded) (parameters : Fin arity → PackedType GF) :
    (ParametricRecursiveBody.data body).fixed (.data guard) parameters = body.fixed guard :=
  fixpoint_coherent _ _ (interp_contractive (.data guard) parameters) (RecursiveBody.interp_contractive guard)
    (fun _ => rfl)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody
