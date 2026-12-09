module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Recursive.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.FunctionRecursiveExternal
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem type_closure_captures {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (fp : A → FunctionParams GF n) (self : Binder) (ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (self :: .named ret :: params.toList)))
    (captures : TypeCtx GF)
    (copy : ∀ tid, Persistent (typeCtx tid captures))
    (send : ∀ source target, typeCtx source captures ⊢ typeCtx target captures)
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      let f := Value.recursive self (.named ret :: params.toList) body closed;
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionSelfInputs self fp f ++ (functionInputs (fp x) args ++ captures))
        (functionBody self (.named ret) params body closed k args)) :
    ⊢ typedInstruction E L captures (.recursive self (.named ret :: params.toList) body)
      (fun v => [.hasty v.toExpr (functionOwnership fp)]) := by
  let f := Value.recursive self (.named ret :: params.toList) body closed
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL Hcaptures
  iapply wp_value (show Language.IntoVal
    (.recursive self (.named ret :: params.toList) body) f from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid f (functionOwnership fp)).mpr
  iapply function_closure_own [] fp self ret params body closed captures copy send
    (fun x κ k args => by simpa only [List.append_nil] using typed x κ k args) tid $$ [] Hcaptures
  iunfold externalCtx
  itrivial

theorem type_rec_captures {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (fp : A → FunctionParams GF n) (self ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (.named self :: .named ret :: params.toList)))
    (captures : TypeCtx GF)
    (copy : ∀ tid, Persistent (typeCtx tid captures))
    (send : ∀ source target, typeCtx source captures ⊢ typeCtx target captures)
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      let f := Value.recursive (.named self) (.named ret :: params.toList) body closed;
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (.hasty f.toExpr (functionOwnership fp) :: (functionInputs (fp x) args ++ captures))
        (functionBody (.named self) (.named ret) params body closed k args)) :
    ⊢ typedInstruction E L captures (.recursive (.named self) (.named ret :: params.toList) body)
      (fun v => [.hasty v.toExpr (functionOwnership fp)]) :=
  type_closure_captures E L fp (.named self) ret params body closed captures copy send typed

theorem type_fn_captures {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (fp : A → FunctionParams GF n) (ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (.anon :: .named ret :: params.toList)))
    (captures : TypeCtx GF)
    (copy : ∀ tid, Persistent (typeCtx tid captures))
    (send : ∀ source target, typeCtx source captures ⊢ typeCtx target captures)
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args ++ captures)
        (functionBody .anon (.named ret) params body closed k args)) :
    ⊢ typedInstruction E L captures (.recursive .anon (.named ret :: params.toList) body)
      (fun v => [.hasty v.toExpr (functionOwnership fp)]) :=
  type_closure_captures E L fp .anon ret params body closed captures copy send typed

theorem type_rec_closed {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (fp : A → FunctionParams GF n) (self ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (.named self :: .named ret :: params.toList)))
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      let f := Value.recursive (.named self) (.named ret :: params.toList) body closed;
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (.hasty f.toExpr (functionOwnership fp) :: functionInputs (fp x) args)
        (functionBody (.named self) (.named ret) params body closed k args)) :
    ⊢ typedInstruction E L [] (.recursive (.named self) (.named ret :: params.toList) body)
      (fun v => [.hasty v.toExpr (functionOwnership fp)]) := by
  apply type_rec_captures E L fp self ret params body closed []
    (fun _ => by change Persistent (iprop(True) : IProp GF); infer_instance) (fun _ _ => entails_refl)
  simpa only [List.append_nil] using typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
