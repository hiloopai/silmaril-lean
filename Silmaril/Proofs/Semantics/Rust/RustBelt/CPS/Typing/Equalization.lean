module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.Lifetime.Equalization.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Lifetime
open CPS.Typing.Borrow (LocalLifetimeIncl)
open Iris Iris.BI Iris.Std Iris.ProgramLogic

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem lctx_lft_incl_refl (E : ExternalCtx) (L : LocalCtx) (κ : Lft) :
    LocalLifetimeIncl (GF := GF) E L κ κ := by
  intro q
  iintro _ !> _
  iapply lft_incl_refl G.atomicName κ

theorem lctx_lft_incl_trans (E : ExternalCtx) (L : LocalCtx) {κ κ' κ'' : Lft}
    (first : LocalLifetimeIncl (GF := GF) E L κ κ') (second : LocalLifetimeIncl (GF := GF) E L κ' κ'') :
    LocalLifetimeIncl (GF := GF) E L κ κ'' := by
  intro q
  iintro HL
  ihave #Hfirst := first q $$ HL
  ihave #Hsecond := second q $$ HL
  iintro !> #HE
  iapply lft_incl_trans G.atomicName κ κ' κ''
  · iapply Hfirst $$ HE
  · iapply Hsecond $$ HE

theorem lctx_lft_incl_external (E : ExternalCtx) (L : LocalCtx) {κ κ' : Lft}
    (member : (κ, κ') ∈ E) : LocalLifetimeIncl (GF := GF) E L κ κ' := by
  have lookup (edges : ExternalCtx) (found : (κ, κ') ∈ edges) :
      externalCtx (GF := GF) edges ⊢ lifetimeIncl κ κ' := by
    induction edges with
    | nil => cases found
    | cons edge tail ih =>
      rcases edge with ⟨left, right⟩
      change iprop(lifetimeIncl left right ∗ externalCtx tail) ⊢ lifetimeIncl κ κ'
      iintro ⟨Hhead, Htail⟩
      rcases List.mem_cons.mp found with h | h
      · cases h
        iexact Hhead
      · iapply ih h $$ Htail
  intro q
  iintro _ !> HE
  have same : lifetimeIncl (GF := GF) κ κ' = lft_incl G.atomicName κ κ' := rfl
  isimp only [← same]
  iapply lookup E member $$ HE

theorem lctx_lft_eq_equivalence (E : ExternalCtx) (L : LocalCtx) :
    Equivalence (LocalLifetimeEq (GF := GF) E L) where
  refl κ := ⟨lctx_lft_incl_refl E L κ, lctx_lft_incl_refl E L κ⟩
  symm h := ⟨h.2, h.1⟩
  trans first second :=
    ⟨lctx_lft_incl_trans E L first.1 second.1, lctx_lft_incl_trans E L second.2 first.2⟩

theorem lctx_lft_incl_congr (E : ExternalCtx) (L : LocalCtx) {κ α κ' α' : Lft}
    (left : LocalLifetimeEq (GF := GF) E L κ α) (right : LocalLifetimeEq (GF := GF) E L κ' α') :
    LocalLifetimeIncl (GF := GF) E L κ κ' ↔ LocalLifetimeIncl (GF := GF) E L α α' :=
  ⟨fun h => lctx_lft_incl_trans E L left.2 (lctx_lft_incl_trans E L h right.1),
    fun h => lctx_lft_incl_trans E L left.1 (lctx_lft_incl_trans E L h right.2)⟩

theorem equalized_external_lft_eq (E : ExternalCtx) (L : LocalCtx) (κ parent : Lft) :
    LocalLifetimeEq (GF := GF) (equalizedExternal E κ parent) L κ parent := ⟨lctx_lft_incl_external _ _ List.mem_cons_self,
    lctx_lft_incl_external _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem lctx_equalize_lft (q : Qp) (κ parent : Lft) :
    ⊢ lftCtx -∗ localLifetimeAt (GF := GF) q κ [parent] ={⊤}=∗
      lifetimeIncl κ parent ∗ lifetimeIncl parent κ := by
  change ⊢ lftCtx -∗ localLifetimeAt (GF := GF) q κ [parent] ={⊤}=∗
    lft_incl G.atomicName κ parent ∗ lft_incl G.atomicName parent κ
  iunfold localLifetimeAt
  iintro _ ⟨%fresh, %eq, Htok, _⟩
  have fold : [parent].foldr lft_intersect static = parent := by
    simp [lft_intersect, static, disjUnion_empty_right]
  rw [fold] at eq
  subst κ
  imod lft_eternalize G.atomicName ⊤ q fresh $$ Htok with #Heternal
  imodintro
  isplitl []
  · iapply lft_intersect_incl_l G.atomicName parent fresh
  · iapply lft_incl_glb G.atomicName parent parent fresh
    · iapply lft_incl_refl G.atomicName parent
    · iapply lft_incl_trans G.atomicName parent static fresh $$ [] Heternal
      iapply lft_incl_static G.atomicName parent

theorem lctx_equalize_lft_context (E : ExternalCtx) (L : LocalCtx) (q : Qp) (κ parent : Lft) :
    ⊢ lftCtx -∗ externalCtx E -∗ localCtxAt (GF := GF) q ((κ, [parent]) :: L) ={⊤}=∗
      externalCtx (equalizedExternal E κ parent) ∗ localCtxAt q L := by
  change ⊢ lftCtx -∗ externalCtx E -∗
    (localLifetimeAt (GF := GF) q κ [parent] ∗ localCtxAt q L) ={⊤}=∗
      (lifetimeIncl κ parent ∗ (lifetimeIncl parent κ ∗ externalCtx E)) ∗ localCtxAt q L
  iintro #HLft HE ⟨Hhead, HL⟩
  imod lctx_equalize_lft q κ parent $$ HLft Hhead with ⟨Hforward, Hbackward⟩
  imodintro
  iframe

theorem typed_body_equalize_lft (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ parent : Lft) (e : Expr) :
    typedBody (equalizedExternal E κ parent) L C T e ⊢
      typedBody E ((κ, [parent]) :: L) C T e := by
  iunfold typedBody
  iintro Hbody %tid #HLft HE Hpool HL HC HT
  iapply fupd_wp
  isimp only [← local_ctx_at_one ((κ, [parent]) :: L)] at HL
  imod lctx_equalize_lft_context E L 1 κ parent $$ HLft HE HL with ⟨HE, HL⟩
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iapply Hbody $$ %tid HLft HE Hpool HL HC HT

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
