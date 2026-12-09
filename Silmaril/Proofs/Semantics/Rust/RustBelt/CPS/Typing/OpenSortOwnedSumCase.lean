module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Owned.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Packed Borrow

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem owned_sum_layout_interp (site : SumCaseSite Γ) (p : Path Γ)
    (allocation : LayoutWidth Γ) (payload : Ty Γ) (frame : LayoutResources Γ) (env : Env GF Γ) :
    (ownedSumLayout p allocation site.sumType payload ++ frame).interp env =
      ownedSumParts (p.interp env) (allocation.interp env)
        (site.arms.map fun arm => (arm.1.interp env).ty) (payload.interp env).ty (frame.interp env) := by
  let types := site.arms.map fun arm => (arm.1.interp env).ty
  have maxWidth : (site.sumType.interp env).ty.size - 1 = sumPayloadSize types := by
    rw [site.variants_interp]
    exact Nat.add_sub_cancel_left 1 (sumPayloadSize types)
  simp only [ownedSumLayout, LayoutResources.interp, List.cons_append, List.nil_append, List.map_cons,
    LayoutResource.interp, LayoutPath.interp, LayoutContents.interp, sumPaddingWidth, sumPaddingOffset,
    LayoutWidth.interp, maxWidth, Int.natCast_add, Int.natCast_one, ownedSumParts]
  rfl

private theorem owned_whole_interp (site : SumCaseSite Γ) (allocation : LayoutWidth Γ) (env : Env GF Γ) :
    (site.ownedWhole allocation).interp env =
      .hasty (site.path.interp env) (ownPtrOwnership (allocation.interp env)
        (packedSum (site.arms.map fun arm => (arm.1.interp env).ty)).size
        (packedSum (site.arms.map fun arm => (arm.1.interp env).ty)).own) := by
  change TypeCtxEntry.hasty _ (ownPtrOwnership _ (site.sumType.interp env).ty.size
    (site.sumType.interp env).ty.own) = _
  rw [site.variants_interp]
  rfl

theorem case_owned_extract (site : SumCaseSite Γ) (allocation : LayoutWidth Γ)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : LayoutContinuations Γ} {T frame : LayoutResources Γ}
    (take : ∀ env : Env GF Γ, TypeCtxIncl (E.interp env) (L.interp env) (T.interp env)
      (LayoutResources.interp env (site.ownedWhole allocation :: frame)))
    (arms : site.OwnedArmsValid allocation E L C frame GF) :
    (LayoutBodyJudgment.mk E L C T (.plain site.code)).Valid GF := by
  intro env
  let types := site.arms.map fun arm => (arm.1.interp env).ty
  let es := site.arms.map fun arm => closeCaptures env site.bindings arm.2
  let p := site.path.interp env
  let n := allocation.interp env
  let ext := E.interp env
  let locals := L.interp env
  let cont := C.interp env
  let rest := frame.interp env
  let whole := TypeCtxEntry.hasty p (ownPtrOwnership n (packedSum types).size (packedSum types).own)
  have wholeEq : (site.ownedWhole allocation).interp env = whole := owned_whole_interp site allocation env
  have extract : TypeCtxExtractHasty ext locals p (ownPtrOwnership n (packedSum types).size (packedSum types).own)
      (T.interp env) rest := by
    change TypeCtxIncl ext locals (T.interp env) (whole :: rest)
    rw [← wholeEq]
    exact take env
  have checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody ext locals cont (ownedSumParts p n types ty rest) e) ∨
      (⊢ typedBody ext locals cont (whole :: rest) e)) types es := by
    apply site.check_arms
    intro arm member
    rcases arms arm member with split | keep
    · left
      exact (owned_sum_layout_interp site site.path allocation arm.1 frame env) ▸ split env
    · right
      rw [← wholeEq]
      exact keep env
  change ⊢ typedBody ext locals cont (T.interp env) (site.code.interp env)
  rw [site.interp_code]
  exact type_case_own ext locals cont (T.interp env) rest p n types es extract checked

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
