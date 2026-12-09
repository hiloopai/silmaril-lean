module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Recursive.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.FunctionRecursive
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.FunctionRecursiveExternal

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Guarded callable introduction with evaluated Copy/Send captures and
the persistent declaration-site external context of appendix S-fn. -/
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
      functionOwnership fp tid [.recursive self (.named ret :: params.toList) body closed] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.function_closure_own
    Ecap fp self ret params body closed captures copy send typed tid

/-- Frozen [`type_rec`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L399-422)
with evaluated captures. `CopyC` is persistence of the whole capture context
at every thread. `SendC` transports that context to the invoking thread.
The body premise is specialized to the actual recursive self value. -/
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
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_rec_captures E L fp self ret params body closed captures
    copy send typed

/-- Frozen [`type_fn`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L424-439).
An anonymous self binder weakens away the recursive entry, retaining the
same evaluated capture context and its Copy and Send obligations. -/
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
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_fn_captures E L fp ret params body closed captures copy send typed

/-- Capture-free frozen
[`type_rec`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L399-422).
The body premise is specialized to the recursive value that the CPS beta
step installs for self. Löb induction supplies its guarded function entry. -/
theorem type_rec_closed {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (fp : A → FunctionParams GF n) (self ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (.named self :: .named ret :: params.toList)))
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      let f := Value.recursive (.named self) (.named ret :: params.toList) body closed;
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (.hasty f.toExpr (functionOwnership fp) :: functionInputs (fp x) args)
        (functionBody (.named self) (.named ret) params body closed k args)) :
    ⊢ typedInstruction E L [] (.recursive (.named self) (.named ret :: params.toList) body)
      (fun v => [.hasty v.toExpr (functionOwnership fp)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_rec_closed E L fp self ret params body closed typed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
