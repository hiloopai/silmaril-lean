module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs
public import Batteries.Data.List.Basic

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.ProgramLogic

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem cctx_interp_subset (tid : NaInvPoolName) {C D : ContCtx GF} (included : D ⊆ C) :
    contCtx tid C ⊢ contCtx tid D := by
  iunfold contCtx
  iintro HC %entry %member
  iapply HC $$ %entry %(included member)

theorem cctx_interp_permut (tid : NaInvPoolName) {C D : ContCtx GF} (perm : C.Perm D) :
    contCtx tid C ⊣⊢ contCtx tid D := ⟨cctx_interp_subset tid perm.symm.subset, cctx_interp_subset tid perm.subset⟩

theorem cctx_interp_nil (tid : NaInvPoolName) :
    contCtx (GF := GF) tid [] ⊣⊢ iprop(True) := by
  constructor
  · iintro _
    itrivial
  · iunfold contCtx
    iintro _ %entry %member
    cases member

theorem cctx_interp_singleton (tid : NaInvPoolName) (entry : ContCtxEntry GF) :
    contCtx tid [entry] ⊣⊢ contCtxEntry tid entry := by
  constructor
  · iunfold contCtx
    iintro HC
    iapply HC $$ %entry %(List.mem_cons_self)
  · iunfold contCtx
    iintro Hentry %x %member
    obtain rfl := List.mem_singleton.mp member
    iexact Hentry

theorem cctx_interp_app (tid : NaInvPoolName) (C D : ContCtx GF) :
    contCtx tid (C ++ D) ⊣⊢ iprop(contCtx tid C ∧ contCtx tid D) := by
  constructor
  · exact and_intro (cctx_interp_subset tid (fun _ h => List.mem_append_left _ h))
      (cctx_interp_subset tid (fun _ h => List.mem_append_right _ h))
  · change iprop(contCtx tid C ∧ contCtx tid D) ⊢
      iprop(∀ entry : ContCtxEntry GF, ⌜entry ∈ C ++ D⌝ -∗ contCtxEntry tid entry)
    iintro H %entry %member
    rcases List.mem_append.mp member with member | member
    · have left : iprop(contCtx tid C ∧ contCtx tid D) ⊢ contCtx tid C := and_elim_l
      ihave HC := left $$ H
      iunfold contCtx at HC
      iapply HC $$ %entry %member
    · have right : iprop(contCtx tid C ∧ contCtx tid D) ⊢ contCtx tid D := and_elim_r
      ihave HD := right $$ H
      iunfold contCtx at HD
      iapply HD $$ %entry %member

theorem cctx_incl_refl (E : ExternalCtx) (C : ContCtx GF) : ContCtxIncl E C C := by
  intro tid
  iintro _ _ HC
  iexact HC

theorem cctx_incl_trans (E : ExternalCtx) {C D F : ContCtx GF}
    (first : ContCtxIncl E C D) (second : ContCtxIncl E D F) : ContCtxIncl E C F := by
  intro tid
  iintro #HLft #HE HC
  iapply second tid $$ HLft HE [HC]
  iapply first tid $$ HLft HE HC

theorem incl_cctx_incl (E : ExternalCtx) {C D : ContCtx GF}
    (included : D ⊆ C) : ContCtxIncl E C D := by
  intro tid
  iintro _ _ HC
  iapply cctx_interp_subset tid included $$ HC

theorem cctx_incl_nil (E : ExternalCtx) (C : ContCtx GF) : ContCtxIncl E C [] := by
  exact incl_cctx_incl E (by simp)

theorem cctx_incl_cons (E : ExternalCtx) (k : Value) (L : LocalCtx) {n : Nat}
    (expected offered : Vector Value n → TypeCtx GF) {C D : ContCtx GF}
    (member : (⟨k, L, n, expected⟩ : ContCtxEntry GF) ∈ C)
    (inputs : ∀ args, TypeCtxIncl E L (offered args) (expected args))
    (tail : ContCtxIncl E C D) :
    ContCtxIncl E C (⟨k, L, n, offered⟩ :: D) := by
  intro tid
  iintro #HLft #HE HC
  iunfold contCtx
  iintro %entry %inCons
  rcases List.mem_cons.mp inCons with rfl | inTail
  · iunfold contCtx at HC
    ihave Htarget := HC $$ %(⟨k, L, n, expected⟩ : ContCtxEntry GF) %member
    iunfold contCtxEntry at Htarget
    iunfold contCtxEntry
    iintro %args Hpool HL HT
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    imod inputs args tid 1 $$ HLft HE HL HT with ⟨HL, HT⟩
    isimp only [local_ctx_at_one L] at HL
    imodintro
    iapply Htarget $$ %args Hpool HL HT
  · ihave HD := tail tid $$ HLft HE HC
    iunfold contCtx at HD
    iapply HD $$ %entry %inTail

theorem cctx_incl_cons_match (E : ExternalCtx) (k : Value) (L : LocalCtx) {n : Nat}
    (expected offered : Vector Value n → TypeCtx GF) {C D : ContCtx GF}
    (tail : ContCtxIncl E C D)
    (inputs : ∀ args, TypeCtxIncl E L (offered args) (expected args)) :
    ContCtxIncl E (⟨k, L, n, expected⟩ :: C) (⟨k, L, n, offered⟩ :: D) := by
  exact cctx_incl_cons E k L expected offered List.mem_cons_self inputs
    (cctx_incl_trans E (incl_cctx_incl E (List.subset_cons_self ..)) tail)

theorem fupd_cctx_interp (tid : NaInvPoolName) (C : ContCtx GF) :
    (|={⊤}=> contCtx tid C) ⊢ contCtx tid C := by
  iintro HC
  iunfold contCtx
  iintro %entry %member
  iunfold contCtxEntry
  iintro %args Hpool HL HT
  iapply fupd_wp
  imod HC with HC
  imodintro
  iunfold contCtx at HC
  ihave Htarget := HC $$ %entry %member
  iunfold contCtxEntry at Htarget
  iapply Htarget $$ %args Hpool HL HT

theorem local_ctx_perm {L U : LocalCtx} (incl : L.Perm U) :
    localCtx (GF := GF) L ⊣⊢ localCtx U := by
  induction incl with
  | nil => exact .rfl
  | cons entry _ ih =>
    obtain ⟨κ, parents⟩ := entry
    exact sep_congr .rfl ih
  | swap a b rest =>
    obtain ⟨κ, parents⟩ := a
    obtain ⟨κ', parents'⟩ := b
    change iprop(localLifetime κ' parents' ∗ localLifetime κ parents ∗ localCtx rest) ⊣⊢
      iprop(localLifetime κ parents ∗ localLifetime κ' parents' ∗ localCtx rest)
    constructor
    · iintro ⟨Hb, Ha, Hrest⟩
      iframe
    · iintro ⟨Ha, Hb, Hrest⟩
      iframe
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem external_ctx_perm {L U : ExternalCtx} (incl : L.Perm U) :
    externalCtx (GF := GF) L ⊣⊢ externalCtx U := by
  induction incl with
  | nil => exact .rfl
  | cons entry _ ih =>
    obtain ⟨κ, α⟩ := entry
    exact sep_congr .rfl ih
  | swap a b rest =>
    obtain ⟨κ, α⟩ := a
    obtain ⟨κ', α'⟩ := b
    change iprop(lifetimeIncl κ' α' ∗ lifetimeIncl κ α ∗ externalCtx rest) ⊣⊢
      iprop(lifetimeIncl κ α ∗ lifetimeIncl κ' α' ∗ externalCtx rest)
    constructor
    · iintro ⟨Hb, Ha, Hrest⟩
      iframe
    · iintro ⟨Ha, Hb, Hrest⟩
      iframe
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem typed_body_llctx_permut (E : ExternalCtx) {L U : LocalCtx} (perm : L.Perm U)
    (C : ContCtx GF) (T : TypeCtx GF) (e : Expr) :
    typedBody E U C T e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hbody %tid HLft HE Hpool HL HC HT
  iapply Hbody $$ %tid HLft HE Hpool [HL] HC HT
  iapply (local_ctx_perm perm).mp $$ HL

theorem typed_body_elctx_permut {E F : ExternalCtx} (perm : E.Perm F)
    (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF) (e : Expr) :
    typedBody F L C T e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hbody %tid HLft HE Hpool HL HC HT
  iapply Hbody $$ %tid HLft [HE] Hpool HL HC HT
  iapply (external_ctx_perm perm).mp $$ HE

theorem typed_body_mono (E : ExternalCtx) (L : LocalCtx) {C D : ContCtx GF}
    {T U : TypeCtx GF} (continuations : ContCtxIncl E C D) (resources : TypeCtxIncl E L T U)
    (e : Expr) : typedBody E L D U e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hbody %tid #HLft #HE Hpool HL HC HT
  iapply fupd_wp
  isimp only [← local_ctx_at_one L] at HL
  imod resources tid 1 $$ HLft HE HL HT with ⟨HL, HU⟩
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iapply Hbody $$ %tid HLft HE Hpool HL [HC] HU
  iapply continuations tid $$ HLft HE HC

theorem type_jump (E : ExternalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (args : List Expr) (values : Vector Value x.arity) {T : TypeCtx GF}
    (evaluated : List.Forall₂ (fun a v => a.toValue = some v ∨ a = v.toExpr) args values.toList)
    (member : x ∈ C) (inputs : TypeCtxIncl E x.lifetimes T (x.inputs values)) :
    ⊢ typedBody E x.lifetimes C T (.app x.continuation.toExpr args) := by
  have appArgs {es : List Expr} {vs : List Value}
      (matchArgs : List.Forall₂ (fun a v => a.toValue = some v ∨ a = v.toExpr) es vs) :
      es = vs.map Value.toExpr := by
    induction matchArgs with
    | nil => rfl
    | cons pair _ ih =>
      simp only [List.map_cons, ← ih, List.cons.injEq, and_true]
      exact pair.elim (fun h => (toExpr_of_toValue h).symm) id
  rw [appArgs evaluated]
  exact .trans (typed_body_jump E C x values member)
    (typed_body_mono E x.lifetimes (cctx_incl_refl E C) inputs _)

theorem type_cont_norec_consequence {n : Nat} (E : ExternalCtx) (entryL bodyL : LocalCtx)
    (C : ContCtx GF) (T : TypeCtx GF) (expected offered : Vector Value n → TypeCtx GF)
    (name : Binder) (params : Vector Binder n) (cont body : Expr)
    (closedCont : cont.Closed (Binder.names (name :: params.toList)))
    (closedBody : body.Closed (Binder.names [name]))
    (inputs : ∀ args, TypeCtxIncl E entryL (offered args) (expected args)) :
    (∀ k : Value, typedBody E bodyL (⟨k, entryL, n, offered⟩ :: C) T
      (Expr.substBinder name k.toExpr body)) ⊢
    (∀ (k : Value) (args : Vector Value n), typedBody E entryL
      C (expected args) (continuationBody name params cont k args)) -∗
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) := by
  iintro Hbody Hcont
  iapply CPS.Typing.type_cont_norec E entryL bodyL C T expected name params cont body closedCont closedBody $$ [Hbody] [Hcont]
  · iintro %k
    iapply typed_body_mono E bodyL
      (cctx_incl_cons_match E k entryL expected offered (cctx_incl_refl E C) inputs)
      (tctx_incl_perm E bodyL (.refl T)) _
    iapply Hbody $$ %k
  · iexact Hcont

theorem type_cont_consequence {n : Nat} (E : ExternalCtx) (entryL bodyL : LocalCtx)
    (C : ContCtx GF) (T : TypeCtx GF) (expected offered : Vector Value n → TypeCtx GF)
    (name : Binder) (params : Vector Binder n) (cont body : Expr)
    (closedCont : cont.Closed (Binder.names (name :: params.toList)))
    (closedBody : body.Closed (Binder.names [name]))
    (inputs : ∀ args, TypeCtxIncl E entryL (offered args) (expected args)) :
    (∀ k : Value, typedBody E bodyL (⟨k, entryL, n, offered⟩ :: C) T
      (Expr.substBinder name k.toExpr body)) ⊢
    (□ ∀ (k : Value) (args : Vector Value n), typedBody E entryL
      (⟨k, entryL, n, offered⟩ :: C) (expected args) (continuationBody name params cont k args)) -∗
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) := by
  iintro Hbody #Hcont
  iapply CPS.Typing.type_cont E entryL bodyL C T expected name params cont body closedCont closedBody $$ [Hbody] [Hcont]
  · iintro %k
    iapply typed_body_mono E bodyL
      (cctx_incl_cons_match E k entryL expected offered (cctx_incl_refl E C) inputs)
      (tctx_incl_perm E bodyL (.refl T)) _
    iapply Hbody $$ %k
  · iintro !> %k %args
    iapply typed_body_mono E entryL
      (cctx_incl_cons_match E k entryL expected offered (cctx_incl_refl E C) inputs)
      (tctx_incl_perm E entryL (.refl (expected args))) _
    iapply Hcont $$ %k %args

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
