module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ}

private theorem interp_append (T U : LayoutResources Γ) (env : Env GF Γ) :
    LayoutResources.interp env (T ++ U) = T.interp env ++ U.interp env :=
  List.map_append

theorem layout_incl_interp {T U : LayoutResources Γ} (derivation : LayoutIncl E L T U)
    (env : Env GF Γ) : TypeCtxIncl (E.interp env) (L.interp env) (T.interp env) (U.interp env) := by
  induction derivation with
  | perm order => exact tctx_incl_perm _ _ (order.map (LayoutResource.interp env))
  | weaken removed tail =>
    intro tid q
    rw [interp_append]
    iintro _ _ HL H
    icases (type_ctx_append tid _ _).mp $$ H with ⟨_, H⟩
    imodintro
    iframe HL H
  | trans _ _ ih₁ ih₂ => exact tctx_incl_trans _ _ ih₁ ih₂
  | frameLeft frame _ ih =>
    rw [interp_append, interp_append]
    exact tctx_incl_trans _ _ (tctx_incl_perm _ _ List.perm_append_comm)
      (tctx_incl_trans _ _ (tctx_incl_frame_r _ _ (frame.interp env) ih)
        (tctx_incl_perm _ _ List.perm_append_comm))
  | frameRight frame _ ih =>
    rw [interp_append, interp_append]
    exact tctx_incl_frame_r _ _ (frame.interp env) ih
  | split mode base fields => exact mode.split base fields E L env
  | merge mode base fields nonempty => exact mode.merge base fields E L env nonempty
  | borrow path allocation ty κ => exact layout_borrow E L path allocation ty κ env
  | reborrowUnique path ty long short incl => exact layout_reborrow_unique E L path ty long short env incl
  | reborrowShared path ty long short incl => exact layout_reborrow_shared E L path ty long short env incl
  | share path ty κ alive => exact layout_share E L path ty κ env alive
  | @subtype p a b source target sourceHasty targetHasty sub =>
    change TypeCtxIncl _ _ [source.interp env] [target.interp env]
    rw [sourceHasty.interp env, targetHasty.interp env]
    exact subtype_tctx_incl _ _ (p.interp env) _ _
      (Packed.subtype_ownership _ _ (a.interp env) (b.interp env) (sub.interp env))
  | @owningSubtype p mode a b source target sourceOwner targetOwner sub =>
    change TypeCtxIncl _ _ [source.interp env] [target.interp env]
    rw [sourceOwner.interp env, targetOwner.interp env]
    exact subtype_tctx_incl _ _ (p.interp env) _ _
      (Packed.subtype_ownership _ _ (mode.interp a env) (mode.interp b env) (mode.subtype sub env))
  | @copy p ty source hasty copy =>
    change TypeCtxIncl _ _ [source.interp env] [source.interp env, source.interp env]
    rw [hasty.interp env]
    exact copy_tctx_incl _ _ (p.interp env) _ (copy.interp env).own_copy
  | ownedContents path allocation ty => exact tctx_incl_perm _ _ (.refl _)

theorem layout_extract_interp {input T rest : LayoutResources Γ}
    (derivation : LayoutExtract E L input T rest) (env : Env GF Γ) :
    TypeCtxExtractCtx (E.interp env) (L.interp env) (input.interp env) (T.interp env) (rest.interp env) := by
  have checked := layout_incl_interp derivation env
  rw [interp_append] at checked
  exact checked

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
