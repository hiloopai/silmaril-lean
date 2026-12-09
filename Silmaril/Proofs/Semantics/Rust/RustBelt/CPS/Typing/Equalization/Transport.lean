module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Batteries.Data.List.Basic

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Shared.UniqueRef
open Iris.ProgramLogic

open Iris Iris.BI Iris.Std Lifetime Packed
open CPS.Typing.Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem lctx_lft_alive_incl (E : ExternalCtx) (L : LocalCtx) {κ target : Lft}
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (incl : LocalLifetimeIncl (GF := GF) E L κ target) :
    LocalLifetimeAlive (GF := GF) E L target := by
  intro F qL hF
  iintro #HE HL
  ihave #Hderive := incl qL $$ HL
  ihave #Hincl := Hderive $$ HE
  imod alive F qL hF $$ HE HL with ⟨%q, Htok, Hclose⟩
  imod lft_incl_acc G.atomicName κ target q F hF $$ Hincl Htok with ⟨%r, Htok, Hback⟩
  imodintro
  iexists r
  iframe Htok
  iintro Htok
  imod Hback $$ Htok with Htok
  iapply Hclose $$ Htok

theorem elctx_sat_nil (E : ExternalCtx) (L : LocalCtx) : ExternalCtxSat (GF := GF) E L [] := by
  intro q
  iintro _ !> _
  iunfold externalCtx
  itrivial

theorem elctx_sat_lft_incl (E : ExternalCtx) (L : LocalCtx) (tail : ExternalCtx) {κ target : Lft}
    (head : LocalLifetimeIncl (GF := GF) E L κ target) (rest : ExternalCtxSat (GF := GF) E L tail) :
    ExternalCtxSat (GF := GF) E L ((κ, target) :: tail) := by
  intro q
  iintro HL
  ihave #Hhead := head q $$ HL
  ihave #Htail := rest q $$ HL
  iintro !> #HE
  have same : lifetimeIncl (GF := GF) κ target = lft_incl G.atomicName κ target := rfl
  isimp only [externalCtx, same]
  isplitl []
  · iapply Hhead $$ HE
  · iapply Htail $$ HE

theorem external_sat_of_inclusions (E : ExternalCtx) (L : LocalCtx) (target : ExternalCtx)
    (edges : ∀ edge ∈ target, LocalLifetimeIncl (GF := GF) E L edge.1 edge.2) :
    ExternalCtxSat (GF := GF) E L target := by
  induction target with
  | nil => exact elctx_sat_nil E L
  | cons edge tail ih =>
    obtain ⟨left, right⟩ := edge
    exact elctx_sat_lft_incl E L tail (edges (left, right) List.mem_cons_self)
      (ih (fun x mem => edges x (List.mem_cons_of_mem _ mem)))

theorem external_sat_map_lifetime_eq (E : ExternalCtx) (L : LocalCtx) (edges : ExternalCtx) (rename : Lft → Lft)
    (known : ∀ edge ∈ edges, LocalLifetimeIncl (GF := GF) E L edge.1 edge.2)
    (equal : ∀ edge ∈ edges, LocalLifetimeEq (GF := GF) E L edge.1 (rename edge.1) ∧
      LocalLifetimeEq (GF := GF) E L edge.2 (rename edge.2)) :
    ExternalCtxSat (GF := GF) E L (edges.map fun (κ, target) => (rename κ, rename target)) := by
  apply external_sat_of_inclusions E L
  intro edge found
  obtain ⟨source, mem, rfl⟩ := List.mem_map.mp found
  obtain ⟨left, right⟩ := equal source mem
  exact (lctx_lft_incl_congr E L left right).mp (known source mem)

theorem typed_body_external_sat (E F : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (sat : ExternalCtxSat (GF := GF) E L F) (e : Expr) :
    typedBody F L C T e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hbody %tid HLft #HE Hpool HL HC HT
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hderive := sat 1 $$ HL
  ihave #HF := Hderive $$ HE
  isimp only [local_ctx_at_one L] at HL
  iapply Hbody $$ %tid HLft HF Hpool HL HC HT

theorem tctx_incl_app (E : ExternalCtx) (L : LocalCtx) {T U V W : TypeCtx GF}
    (left : TypeCtxIncl E L T U) (right : TypeCtxIncl E L V W) :
    TypeCtxIncl E L (T ++ V) (U ++ W) := by
  intro tid q
  iintro #HLft #HE HL HTV
  icases (type_ctx_append tid T V).mp $$ HTV with ⟨HT, HV⟩
  imod left tid q $$ HLft HE HL HT with ⟨HL, HU⟩
  imod right tid q $$ HLft HE HL HV with ⟨HL, HW⟩
  imodintro
  iframe HL
  iapply (type_ctx_append tid U W).mpr
  iframe

theorem tctx_incl_forall₂ (E : ExternalCtx) (L : LocalCtx) {T U : TypeCtx GF}
    (entries : List.Forall₂ (fun t u => TypeCtxIncl E L [t] [u]) T U) :
    TypeCtxIncl E L T U := by
  induction entries with
  | nil => exact tctx_incl_perm E L (.refl _)
  | cons head _ ih => exact tctx_incl_app E L head ih

theorem tctx_incl_blocked_lifetime (E : ExternalCtx) (L : LocalCtx) (p : Expr) (own : Ownership GF) {κ target : Lft}
    (incl : LocalLifetimeIncl (GF := GF) E L κ target) :
    TypeCtxIncl E L [.blocked p κ own] [.blocked p target own] := by
  intro tid q
  iintro _ #HE HL HT
  ihave #Hderive := incl q $$ HL
  ihave #Hincl := Hderive $$ HE
  isimp only [typeCtx, typeCtxEntry] at HT
  icases HT with ⟨⟨%v, %eval, Hrecover⟩, _⟩
  imodintro
  iframe HL
  isimp only [typeCtx, typeCtxEntry]
  isplitl [Hrecover]
  · iexists v
    isplitl []
    · ipureintro
      exact eval
    · iintro Hd
      imod lft_incl_dead G.atomicName κ target ⊤ CoPset.subseteq_top $$ Hincl Hd with Hd
      iapply Hrecover $$ Hd
  · itrivial

theorem tctx_incl_unique_lifetime (E : ExternalCtx) (L : LocalCtx) (p : Expr) (ty : PackedType GF)
    {source target : Lft} (incl : LocalLifetimeIncl (GF := GF) E L target source) :
    TypeCtxIncl E L [.hasty p (packedUniqueRef source ty).own] [.hasty p (packedUniqueRef target ty).own] := by
  have refl := subtype_refl E L ty
  have sub := uniq_mono E L source target ty ty incl ⟨refl, refl⟩
  exact subtype_tctx_incl E L p _ _ (subtype_ownership E L _ _ sub)

theorem tctx_incl_shared_lifetime (E : ExternalCtx) (L : LocalCtx) (p : Expr) (source target : PackedType GF)
    {κ κ' : Lft} (incl : LocalLifetimeIncl (GF := GF) E L κ' κ) (pointee : subtype E L source target) :
    TypeCtxIncl E L [.hasty p (sharedRef κ source).own] [.hasty p (sharedRef κ' target).own] := by
  have sub := shr_mono E L κ κ' source target incl pointee
  exact subtype_tctx_incl E L p _ _ (subtype_ownership E L _ _ sub)

theorem local_singleton_parent_atom (q : Qp) (κ parent : Lft) (atom : AtomicLft)
    (member : atom ∈ parent) :
    localLifetimeAt (GF := GF) q κ [parent] ⊢ ⌜atom ∈ κ⌝ := by
  iunfold localLifetimeAt
  iintro ⟨%fresh, %shape, _, _⟩
  ipureintro
  rw [shape]
  exact mem_disjUnion_iff.mpr (.inl (mem_disjUnion_iff.mpr (.inl member)))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
