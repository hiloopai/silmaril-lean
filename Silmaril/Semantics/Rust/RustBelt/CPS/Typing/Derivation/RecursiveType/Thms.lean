module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveType

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]

theorem mapLifetime_guarded {α β : Type} (f : α → β) {body : RecursiveBody α}
    (guard : body.Guarded) : (body.mapLifetime f).Guarded :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.mapLifetime_guarded f guard

theorem mapLifetime_comp {α β γ : Type} (f : α → β) (g : β → γ) (body : RecursiveBody α) :
    (body.mapLifetime f).mapLifetime g = body.mapLifetime (g ∘ f) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.mapLifetime_comp f g body

theorem requirements_map {α β : Type} (f : α → β)
    (self : Requirements α) (body : RecursiveBody α) :
    (body.requirements self).map f = (body.mapLifetime f).requirements (self.map f) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.requirements_map f self body

theorem fixed_requirements_map {α β : Type} (f : α → β)
    (body : RecursiveBody α) :
    body.fixedRequirements.map f = (body.mapLifetime f).fixedRequirements :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.fixed_requirements_map f body

theorem interp_width (body : RecursiveBody) (self : PackedType GF) :
    (body.interp self).size = body.width self.size :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.interp_width body self

/-- Interpret the open type body at any packed substitution for its variable. -/
theorem interp_nonexpansive (body : RecursiveBody) :
    TypeNonExpansive (fun self : PackedType GF => body.interp self) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.interp_nonexpansive body

/-- The source's syntactic guard implies its exact mixed-index contractiveness. -/
theorem interp_contractive {body : RecursiveBody} (guarded : body.Guarded) :
    TypeContractive (fun self : PackedType GF => body.interp self) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.interp_contractive guarded

/-- Frozen `type_fixpoint` with contractiveness derived from the grammar. -/
noncomputable def fixed (body : RecursiveBody) (guarded : body.Guarded) : PackedType GF :=
  type_fixpoint (fun self => body.interp self) (interp_contractive guarded)

theorem fixed_unfold (body : RecursiveBody) (guarded : body.Guarded) :
    body.fixed (GF := GF) guarded = body.interp (body.fixed guarded) :=
  type_fixpoint_unfold _ (interp_contractive guarded)

theorem fixed_width (body : RecursiveBody) (guarded : body.Guarded) :
    (body.fixed (GF := GF) guarded).size = body.width 1 :=
  (congrArg PackedType.size (fixed_unfold body guarded)).trans <|
    ((interp_contractive (GF := GF) guarded) 0 (a := body.fixed guarded) (b := boolPacked) trivial).1.trans
      (interp_width body boolPacked)

noncomputable def fixedWf (body : RecursiveBody) (guarded : body.Guarded) :
    TyWf (body.fixed (GF := GF) guarded) :=
  type_fixpoint_wf (fun self => body.interp self) (interp_contractive guarded) body.interpWf

theorem fixed_wf_requirements (body : RecursiveBody) (guarded : body.Guarded) :
    (body.fixedWf (GF := GF) guarded).lfts = body.fixedRequirements.lifetimes ∧
      (body.fixedWf (GF := GF) guarded).wfE = body.fixedRequirements.external :=
  ⟨rfl, rfl⟩

theorem fixed_unfold_eqtype (E : ExternalCtx) (L : LocalCtx) (body : RecursiveBody) (guarded : body.Guarded) :
    eqtype E L (body.fixed (GF := GF) guarded) (body.interp (body.fixed guarded)) :=
  fixpoint_unfold_eqtype E L _ (interp_contractive guarded)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
