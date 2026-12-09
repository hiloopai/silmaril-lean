module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Recursive.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem external_append (E F : ExternalCtx) :
    (iprop(externalCtx E ∗ externalCtx F) : IProp GF) ⊢ externalCtx (E ++ F) := by
  induction E with
  | nil =>
    rw [List.nil_append]
    iintro ⟨_, HF⟩
    iexact HF
  | cons edge rest ih =>
    rcases edge with ⟨κ, parent⟩
    simp only [List.cons_append, externalCtx]
    iintro ⟨⟨Hedge, HE⟩, HF⟩
    iframe Hedge
    iapply ih $$ [HE HF]
    iframe

private theorem self_inputs {A : Type} {n : Nat} (self : Binder)
    (fp : A → FunctionParams GF n) (f : Value) (tid receiver : NaInvPoolName) :
    functionOwnership fp tid [f] ⊢ typeCtx receiver (functionSelfInputs self fp f) := by
  cases self with
  | anon =>
    iintro _
    isimp only [functionSelfInputs, typeCtx]
    itrivial
  | named name =>
    exact (type_ctx_value receiver f (functionOwnership fp)).mpr

theorem function_closure_own {A : Type} {n : Nat} (Ecap : ExternalCtx)
    (fp : A → FunctionParams GF n) (self : Binder) (ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (self :: .named ret :: params.toList))) (captures : TypeCtx GF)
    (copy : ∀ tid, Persistent (typeCtx tid captures))
    (send : ∀ source target, typeCtx source captures ⊢ typeCtx target captures)
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      let f := Value.recursive self (.named ret :: params.toList) body closed;
      ⊢ typedBody ((fp x).external κ ++ Ecap) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionSelfInputs self fp f ++ (functionInputs (fp x) args ++ captures))
        (functionBody self (.named ret) params body closed k args))
    (tid : NaInvPoolName) :
    ⊢ externalCtx Ecap -∗ typeCtx tid captures -∗
      functionOwnership fp tid [.recursive self (.named ret :: params.toList) body closed] := by
  let f := Value.recursive self (.named ret :: params.toList) body closed
  letI : Persistent (typeCtx tid captures) := copy tid
  iintro #HEcap #Hcaptures
  iloeb as IH
  iunfold functionOwnership
  iexists self, (.named ret), params, body, closed
  isplit
  · ipureintro
    rfl
  inext
  iintro %x %κ %k %args !>
  iunfold typedBody
  iintro %receiver HLft #HE Hpool HL HC HT
  ihave #Hext := external_append ((fp x).external κ) Ecap $$ [HE HEcap]
  · isplitl []
    · iexact HE
    · iexact HEcap
  have checked := typed x κ k args
  unfold typedBody at checked
  iapply checked $$ %receiver HLft Hext Hpool HL HC [HT]
  iapply (type_ctx_append receiver _ _).mpr
  isplitl []
  · iapply self_inputs self fp f tid receiver $$ IH
  · iapply (type_ctx_append receiver _ _).mpr
    iframe HT
    iapply send tid receiver $$ Hcaptures

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
