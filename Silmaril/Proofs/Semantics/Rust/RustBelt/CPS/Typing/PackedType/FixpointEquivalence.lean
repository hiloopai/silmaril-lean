module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Monotone.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Iris Iris.Std Iris.BI Iris.OFE

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem subtype_right_limit_preserving (E : ExternalCtx) (L : LocalCtx) (source : PackedType GF) :
    LimitPreserving (fun target => subtype E L source target) := by
  unfold subtype
  refine LimitPreserving.forall _ fun q => ?_
  letI : NonExpansive (fun target : PackedType GF =>
      iprop(localCtxAt q L -∗ □ (externalCtx E -∗ type_incl source target))) :=
    ⟨fun _ _ _ h =>
      wand_ne.ne .rfl (intuitionistically_ne.ne (wand_ne.ne .rfl (type_incl_ne.ne .rfl h)))⟩
  exact limitPreserving_emp_valid _

theorem fixpoint_proper (E : ExternalCtx) (L : LocalCtx)
    (T₁ T₂ : PackedType GF → PackedType GF)
    (guard₁ : TypeContractive T₁) (guard₂ : TypeContractive T₂)
    (proper : ∀ a b, eqtype E L a b → eqtype E L (T₁ a) (T₂ b)) :
    eqtype E L (type_fixpoint T₁ guard₁) (type_fixpoint T₂ guard₂) := by
  letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
  letI : Contractive (Nat.repeat T₁ 2) := type_2_contractive guard₁
  let target := type_fixpoint T₂ guard₂
  change eqtype E L (fixpointK 2 T₁) target
  refine fixpointK_ind 2 T₁ (fun source => eqtype E L source target)
    (fun _ _ same h => same ▸ h) target ⟨subtype_refl E L target, subtype_refl E L target⟩ ?_
    ((subtype_left_limit_preserving E L target).and (subtype_right_limit_preserving E L target))
  intro source same
  have unfolded := proper source target same
  rwa [← type_fixpoint_unfold T₂ guard₂] at unfolded

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
