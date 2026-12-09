module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Lifetime.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Function.BorrowedCall

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `type_call_iris'` for value paths.
The return restores the caller’s exact loan and local fraction at the original thread index. -/
theorem type_call_iris_borrowed_values {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (κs : List Lft) (x : A) (fp : A → FunctionParams GF n) (args : Vector Value n)
    (q qL : Qp) (tid : NaInvPoolName) (f k : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E κs κ) L ((fp x).external κ)) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtxAt qL L -∗
      lft_tok G.atomicName q (κs.foldr lft_intersect static) -∗ functionOwnership fp tid [f] -∗
      typeCtx tid (functionInputs (fp x) args) -∗ borrowedCallResult tid L qL κs q (fp x).result k -∗
      WP (callValues f args k) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_call_iris_borrowed_values
    E L κs x fp args q qL tid f k env

/-- Frozen `type_call_iris'` (`function.v:245–302`).
Evaluate the hasty function and argument paths in CPS order before using the borrowed-lifetime call. -/
theorem type_call_iris_borrowed_paths {A : Type} (E : ExternalCtx) (L : LocalCtx)
    (κs : List Lft) (x : A) (p : Expr) (ps : List Expr)
    (fp : A → FunctionParams GF ps.length) (q qL : Qp) (tid : NaInvPoolName) (k : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E κs κ) L ((fp x).external κ)) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtxAt qL L -∗
      lft_tok G.atomicName q (κs.foldr lft_intersect static) -∗
      typeCtxEntry tid (.hasty p (functionOwnership fp)) -∗ typeCtx tid (callPathInputs (fp x) ps) -∗
      borrowedCallResult tid L qL κs q (fp x).result k -∗ WP (callPaths p ps k) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_call_iris_borrowed_paths
    E L κs x p ps fp q qL tid k env

/-- Frozen `type_call'` (`function.v:324–341`).
Lend the requested lifetimes from the caller context and restore the full local fraction before jumping. -/
theorem type_call'_paths {A : Type} (E : ExternalCtx) (L : LocalCtx)
    (κs : List Lft) (T : TypeCtx GF) (p : Expr) (ps : List Expr)
    (fp : A → FunctionParams GF ps.length) (k : Value) (x : A)
    (alive : ∀ κ ∈ κs, LocalLifetimeAlive (GF := GF) E L κ)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E κs κ) L ((fp x).external κ)) :
    ⊢ typedBody E L [⟨k, L, 1, fun vs => .hasty vs[0].toExpr (packedBox (fp x).result) :: T⟩]
      (.hasty p (functionOwnership fp) :: (callPathInputs (fp x) ps ++ T))
      (callPaths p ps k) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_call'_paths
    E L κs T p ps fp k x alive env

/-- Compose frozen `type_call'` (`function.v:324–341`) with the context
adaptations of `type_call` (`function.v:345–362`). The selected loan list
may be any list of live lifetimes, as in appendix F-call. -/
theorem type_call_with_lifetimes {A : Type} {n : Nat} (x : A) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (fp : A → FunctionParams GF n)
    (arity : ps.length = n) (lent : List Lft)
    (k : Value) (out : Vector Value 1 → TypeCtx GF)
    (memFn : .hasty p (functionOwnership fp) ∈ T)
    (alive : ∀ κ ∈ lent, LocalLifetimeAlive (GF := GF) E L κ)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E lent κ) L ((fp x).external κ))
    (extract : TypeCtxExtractCtx E L (callPathInputs (fp x) ps) T rest)
    (memK : (⟨k, L, 1, out⟩ : ContCtxEntry GF) ∈ C)
    (result : ∀ r : Value, TypeCtxIncl E L (.hasty r.toExpr (packedBox (fp x).result) :: rest)
      (out (Vector.singleton r))) :
    ⊢ typedBody E L C T (callPaths p ps k) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_call_with_lifetimes
    x E L C T rest p ps fp arity lent k out memFn alive env extract memK result

/-- Frozen `type_call` (`function.v:345–362`).
Retain the persistent function entry, extract argument entries, borrow the caller’s local lifetime list, and apply the result inclusion before the original continuation. -/
theorem type_call {A : Type} (x : A) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (fp : A → FunctionParams GF ps.length)
    (k : Value) (out : Vector Value 1 → TypeCtx GF)
    (memFn : .hasty p (functionOwnership fp) ∈ T)
    (alive : ∀ κ ∈ L.map Prod.fst, LocalLifetimeAlive (GF := GF) E L κ)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) κ) L ((fp x).external κ))
    (extract : TypeCtxExtractCtx E L (callPathInputs (fp x) ps) T rest)
    (memK : (⟨k, L, 1, out⟩ : ContCtxEntry GF) ∈ C)
    (result : ∀ r : Value, TypeCtxIncl E L (.hasty r.toExpr (packedBox (fp x).result) :: rest)
      (out (Vector.singleton r))) :
    ⊢ typedBody E L C T (callPaths p ps k) :=
  type_call_with_lifetimes
    x E L C T rest p ps fp rfl (L.map Prod.fst) k out memFn alive env extract memK result

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
