module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortFunction

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Lifetime Packed

variable {Γ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem CaptureTy.sound {ty : Ty Γ} (checked : CaptureTy Γ ty) (env : Env GF Γ) :
    PackedCopy (ty.interp env).ty ∧ Send (ty.interp env).ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.capture_ty_sound checked env

theorem CaptureContext.copy {T : Resources Γ} (checked : CaptureContext Γ T)
    (env : Env GF Γ) (tid : NaInvPoolName) : Persistent (typeCtx tid (T.interp env)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.capture_context_copy checked env tid

theorem CaptureContext.send {T : Resources Γ} (checked : CaptureContext Γ T)
    (env : Env GF Γ) (source receiver : NaInvPoolName) :
    typeCtx source (T.interp env) ⊢ typeCtx receiver (T.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.capture_context_send checked env source receiver

theorem FunctionIntro.code_eq (fn : FunctionIntro Γ n) (env : Env GF Γ) :
    fn.code.interp env = (fn.value env).toExpr :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.function_code_eq fn env

/-- Guarded callable ownership with the interpreted declaration-site
external facts and the checked reusable resource context. -/
theorem FunctionIntro.own (fn : FunctionIntro Γ n) (sig : CallSignature Γ m n)
    {E : Edges Γ} {T : Resources Γ} (captures : CaptureContext Γ T)
    (body : fn.BodyValid sig E T GF) (env : Env GF Γ) (tid : NaInvPoolName) :
    ⊢ externalCtx (E.interp env) -∗ typeCtx tid (T.interp env) -∗
      functionOwnership (sig.interp env) tid [fn.value env] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.function_intro_own fn sig captures body env tid

/-- Open S-fn ([appendix p. 13](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=13),
[frozen `type_rec` and `type_fn`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L399-439)).
The body has the selected function context and the persistent declaration
facts, with a guarded self entry precisely for named recursion. -/
theorem FunctionIntro.valid (fn : FunctionIntro Γ n) (sig : CallSignature Γ m n)
    {E : Edges Γ} {L : LocalLifetimes Γ} {T : Resources Γ}
    (captures : CaptureContext Γ T) (body : fn.BodyValid sig E T GF) :
    (fn.instruction sig E L T).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.function_intro_valid fn sig captures body

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
