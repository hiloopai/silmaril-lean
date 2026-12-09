module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Iris Iris.BI Iris.Std Lifetime Packed Shared
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem external_append (E F : ExternalCtx) :
    iprop(externalCtx (GF := GF) E ∗ externalCtx F) ⊢ externalCtx (E ++ F) := by
  induction E with
  | nil =>
    rw [List.nil_append]
    iintro ⟨_, HF⟩
    iexact HF
  | cons edge E ih =>
    simp only [List.cons_append, externalCtx]
    iintro ⟨⟨#Hedge, HE⟩, HF⟩
    iframe Hedge
    iapply ih
    iframe

private theorem box_entry_incl (tid : NaInvPoolName) (p : Expr) (source target : PackedType GF) :
    ⊢ type_incl source target -∗
      typeCtxEntry tid (.hasty p (packedBox source)) -∗
      typeCtxEntry tid (.hasty p (packedBox target)) := by
  iintro #Hsub
  have lift := Shared.OwnedPointer.box_type_incl source target
  ihave Hlater : iprop(▷ type_incl source target) $$ [Hsub]
  · inext
    iexact Hsub
  ihave Hboxed := lift $$ Hlater
  iunfold type_incl at Hboxed
  iunfold pointeeTypeIncl at Hboxed
  icases Hboxed with ⟨_, #Hown, _⟩
  iunfold typeCtxEntry
  iintro ⟨%v, %evaluates, H⟩
  iexists v
  isplitr
  · ipureintro
    exact evaluates
  have sourceOwn : (Shared.OwnedPointer.packedBox source).toPointee.own = packedBox source :=
    Shared.OwnedPointer.packedBox_own source
  have targetOwn : (Shared.OwnedPointer.packedBox target).toPointee.own = packedBox target :=
    Shared.OwnedPointer.packedBox_own target
  isimp only [sourceOwn, targetOwn] at Hown
  iapply Hown $$ %tid %([v]) H

private noncomputable def boxedInputs (tid : NaInvPoolName) (args : List Value) (tys : List (PackedType GF)) :
    IProp GF :=
  typeCtx tid (args.zipWith (fun v ty => .hasty v.toExpr (packedBox ty)) tys)

private theorem inputs_incl (E : ExternalCtx) (L : LocalCtx) (q : Qp)
    {source target : List (PackedType GF)}
    (steps : List.Forall₂ (subtype E L) source target) :
    localCtxAt (GF := GF) q L ⊢
      □ (externalCtx E -∗ ∀ (tid : NaInvPoolName) (args : List Value),
        boxedInputs tid args source -∗ boxedInputs tid args target) := by
  induction steps with
  | nil =>
    iintro _ !> _ %tid %args H
    iexact H
  | @cons a b left right head tail ih =>
    iintro HL
    icases persistent_entails_right (wand_entails (head q)) $$ HL with ⟨#Hhead, HL⟩
    ihave #Htail := ih $$ HL
    iintro !> #HE %tid %args
    cases args with
    | nil =>
      isimp only [boxedInputs, List.zipWith_nil_left]
      iintro H
      iexact H
    | cons v vs =>
      simp only [boxedInputs, List.zipWith_cons_cons, typeCtx]
      iintro ⟨Hv, Hvs⟩
      isplitl [Hv]
      · ihave #Hsub := Hhead $$ HE
        iapply box_entry_incl tid v.toExpr a b $$ Hsub Hv
      · iapply Htail $$ HE %tid %vs Hvs

private theorem return_incl (tid : NaInvPoolName) (κ : Lft) (k : Value)
    (source target : PackedType GF) :
    ⊢ type_incl source target -∗
      contCtx tid [returnCont κ k (packedBox target)] -∗
      contCtx tid [returnCont κ k (packedBox source)] := by
  iunfold contCtx
  iintro #Hsub HK %entry %mem
  rcases List.mem_singleton.mp mem with rfl
  iunfold contCtxEntry
  isimp only [returnCont, typeCtx]
  iintro %ret HP HL ⟨Hr, _⟩
  ihave Hr := box_entry_incl tid (ret[0]).toExpr source target $$ Hsub Hr
  have member : returnCont κ k (packedBox target) ∈ [returnCont κ k (packedBox target)] :=
    List.mem_singleton_self _
  ihave HK := HK $$ %(returnCont κ k (packedBox target)) %member
  iunfold contCtxEntry at HK
  isimp only [returnCont, typeCtx] at HK
  iapply HK $$ %ret HP HL [Hr]
  iframe Hr

private theorem packed_function_incl {A B : Type} {n : Nat}
    (source : B → FunctionParams GF n) (target : A → FunctionParams GF n) :
    ⊢ (□ ∀ (tid : NaInvPoolName) (vs : List Value),
        functionOwnership source tid vs -∗ functionOwnership target tid vs) -∗
      type_incl (packedFunction source) (packedFunction target) := by
  change ⊢ (□ ∀ (tid : NaInvPoolName) (vs : List Value),
        functionOwnership source tid vs -∗ functionOwnership target tid vs) -∗
    iprop(⌜(1 : Nat) = 1⌝ ∗
    (□ ∀ (tid : NaInvPoolName) (vs : List Value), functionOwnership source tid vs -∗
      functionOwnership target tid vs) ∗
    (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location),
      fracturedShared (functionOwnership source) κ tid l -∗
        fracturedShared (functionOwnership target) κ tid l))
  iintro #Hown
  isplitl []
  · ipureintro
    rfl
  isplitl []
  · iintro !>
    iexact Hown
  iintro !> %κ %tid %l
  iunfold fracturedShared
  iintro ⟨%vs, Hcells, HP⟩
  iexists vs
  iframe Hcells
  inext
  iapply Hown $$ %tid %vs HP

theorem fn_subtype_map {A B : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (source : B → FunctionParams GF n) (target : A → FunctionParams GF n) (select : A → B)
    (variance : ∀ x κ, let EE := E ++ (target x).external κ
      ExternalCtxSat (GF := GF) EE L ((source (select x)).external κ) ∧
        List.Forall₂ (subtype EE L) (target x).args.toList (source (select x)).args.toList ∧
        subtype EE L (source (select x)).result (target x).result) :
    subtype E L (packedFunction source) (packedFunction target) := by
  intro q
  iintro HL
  ihave #Hvariance : iprop(∀ (x : A) (κ : Lft), □ (externalCtx (E ++ (target x).external κ) -∗
      externalCtx ((source (select x)).external κ) ∗
      (∀ (tid : NaInvPoolName) (args : List Value), boxedInputs tid args (target x).args.toList -∗
        boxedInputs tid args (source (select x)).args.toList) ∗
      type_incl (source (select x)).result (target x).result)) $$ [HL]
  · iintro %x %κ
    obtain ⟨env, args, result⟩ := variance x κ
    icases persistent_entails_right (wand_entails (env q)) $$ HL with ⟨#Henv, HL⟩
    icases persistent_entails_right (inputs_incl _ L q args) $$ HL with ⟨#Hargs, HL⟩
    ihave #Hresult := result q $$ HL
    iintro !> #HEE
    ihave #Henv := Henv $$ HEE
    ihave #Hargs := Hargs $$ HEE
    ihave #Hresult := Hresult $$ HEE
    iframe Henv Hargs Hresult
  iintro !> #HE
  iapply packed_function_incl source target
  iintro !> %_tid %vs Hf
  iunfold functionOwnership at Hf
  iunfold functionOwnership
  icases Hf with ⟨%self, %ret, %params, %body, %closed, %shape, #Hf⟩
  iexists self, ret, params, body, closed
  isplitr
  · ipureintro
    exact shape
  inext
  iintro %x %κ %k %args
  iunfold typedBody
  iintro !> %tid #Hreg #Hext Hpool HL HC HT
  ihave #HEE := external_append E ((target x).external κ) $$ [HE Hext]
  · iframe HE Hext
  icases Hvariance $$ %x %κ HEE with ⟨#Henv, #Hargs, #Hresult⟩
  isimp only [functionInputs] at HT
  isimp only [boxedInputs] at Hargs
  ihave HT := Hargs $$ %tid %(args.toList) HT
  ihave HC := return_incl tid κ k (source (select x)).result (target x).result $$ Hresult HC
  ihave Hbody := Hf $$ %(select x) %κ %k %args
  iunfold typedBody at Hbody
  isimp only [functionInputs] at Hbody
  iapply Hbody $$ %tid Hreg Henv Hpool HL HC HT

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
