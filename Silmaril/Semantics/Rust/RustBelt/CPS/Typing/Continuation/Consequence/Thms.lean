module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs
public import Batteries.Data.List.Basic

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Membership weakening of the additive continuation interpretation. -/
theorem cctx_interp_subset (tid : NaInvPoolName) {C D : ContCtx GF} (included : D ⊆ C) :
    contCtx tid C ⊢ contCtx tid D :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_interp_subset tid included

/-!
Source [`cont_context.v:26–59`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L26-59).
List structure is interpreted additively, so a call selects a single linear contract.
-/

/-- Frozen continuation-context interpretation under permutation. -/
theorem cctx_interp_permut (tid : NaInvPoolName) {C D : ContCtx GF} (perm : C.Perm D) :
    contCtx tid C ⊣⊢ contCtx tid D :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_interp_permut tid perm

/-- Frozen empty continuation context. -/
theorem cctx_interp_nil (tid : NaInvPoolName) :
    contCtx (GF := GF) tid [] ⊣⊢ iprop(True) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_interp_nil tid

/-- Frozen singleton continuation context. -/
theorem cctx_interp_singleton (tid : NaInvPoolName) (entry : ContCtxEntry GF) :
    contCtx tid [entry] ⊣⊢ contCtxEntry tid entry :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_interp_singleton tid entry

/-- Frozen append of continuation contexts is additive conjunction. -/
theorem cctx_interp_app (tid : NaInvPoolName) (C D : ContCtx GF) :
    contCtx tid (C ++ D) ⊣⊢ iprop(contCtx tid C ∧ contCtx tid D) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_interp_app tid C D

/-- Frozen head and tail interpretation. -/
theorem cctx_interp_cons (tid : NaInvPoolName) (entry : ContCtxEntry GF) (C : ContCtx GF) :
    contCtx tid (entry :: C) ⊣⊢ iprop(contCtxEntry tid entry ∧ contCtx tid C) :=
  (cctx_interp_app tid [entry] C).trans (and_congr (cctx_interp_singleton tid entry) .rfl)

/-- Frozen continuation-context implication is reflexive. -/
theorem cctx_incl_refl (E : ExternalCtx) (C : ContCtx GF) : ContCtxIncl E C C :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_incl_refl E C

/-- Compose context implications using the same lifetime registry and environment. -/
theorem cctx_incl_trans (E : ExternalCtx) {C D F : ContCtx GF}
    (first : ContCtxIncl E C D) (second : ContCtxIncl E D F) : ContCtxIncl E C F :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_incl_trans E first second

/-- Frozen [`incl_cctx_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L80-84). -/
theorem incl_cctx_incl (E : ExternalCtx) {C D : ContCtx GF}
    (included : D ⊆ C) : ContCtxIncl E C D :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.incl_cctx_incl E included

/-- Frozen `cctx_incl_nil` forgets all continuation contracts. -/
theorem cctx_incl_nil (E : ExternalCtx) (C : ContCtx GF) : ContCtxIncl E C [] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_incl_nil E C

/-- Frozen [`cctx_incl_cons`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L103-114).
A selected entry receives the same argument vector at the same arity and
entry lifetime. Convert inputs contravariantly at the full mask. -/
theorem cctx_incl_cons (E : ExternalCtx) (k : Value) (L : LocalCtx) {n : Nat}
    (expected offered : Vector Value n → TypeCtx GF) {C D : ContCtx GF}
    (member : (⟨k, L, n, expected⟩ : ContCtxEntry GF) ∈ C)
    (inputs : ∀ args, TypeCtxIncl E L (offered args) (expected args))
    (tail : ContCtxIncl E C D) :
    ContCtxIncl E C (⟨k, L, n, offered⟩ :: D) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_incl_cons E k L expected offered member inputs tail

/-- Frozen [`cctx_incl_cons_match`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L86-98). -/
theorem cctx_incl_cons_match (E : ExternalCtx) (k : Value) (L : LocalCtx) {n : Nat}
    (expected offered : Vector Value n → TypeCtx GF) {C D : ContCtx GF}
    (tail : ContCtxIncl E C D)
    (inputs : ∀ args, TypeCtxIncl E L (offered args) (expected args)) :
    ContCtxIncl E (⟨k, L, n, expected⟩ :: C) (⟨k, L, n, offered⟩ :: D) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.cctx_incl_cons_match E k L expected offered tail inputs

/-- Frozen [`fupd_cctx_interp`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L61-67).
Defer the full-mask update until the selected continuation is invoked. -/
theorem fupd_cctx_interp (tid : NaInvPoolName) (C : ContCtx GF) :
    (|={⊤}=> contCtx tid C) ⊢ contCtx tid C :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.fupd_cctx_interp tid C

/-- Permute the complete local context with its ending obligations. -/
theorem local_ctx_perm {L U : LocalCtx} (perm : L.Perm U) :
    localCtx (GF := GF) L ⊣⊢ localCtx U :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.local_ctx_perm perm

/-- Permute the persistent external inclusion assumptions. -/
theorem external_ctx_perm {E F : ExternalCtx} (perm : E.Perm F) :
    externalCtx (GF := GF) E ⊣⊢ externalCtx F :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.external_ctx_perm perm

/-- Frozen [`typed_body_llctx_permut`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L18-23). -/
theorem typed_body_llctx_permut (E : ExternalCtx) {L U : LocalCtx} (perm : L.Perm U)
    (C : ContCtx GF) (T : TypeCtx GF) (e : Expr) :
    typedBody E U C T e ⊢ typedBody E L C T e :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_llctx_permut E perm C T e

/-- Frozen [`typed_body_elctx_permut`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L25-30). -/
theorem typed_body_elctx_permut {E F : ExternalCtx} (perm : E.Perm F)
    (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF) (e : Expr) :
    typedBody F L C T e ⊢ typedBody E L C T e :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_elctx_permut perm L C T e

/-- Frozen [`typed_body_mono`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L32-46).
The caller supplies both context implications under its external environment.
Type-context conversion returns the local context at fraction one. -/
theorem typed_body_mono (E : ExternalCtx) (L : LocalCtx) {C D : ContCtx GF}
    {T U : TypeCtx GF} (continuations : ContCtxIncl E C D) (resources : TypeCtxIncl E L T U)
    (e : Expr) : typedBody E L D U e ⊢ typedBody E L C T e :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_mono E L continuations resources e

/-- RustBelt [appendix F-consequence](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=11).
Resource conversion uses the caller's local context before its permutation. -/
theorem type_consequence (E : ExternalCtx) {L U : LocalCtx} (lifetimes : L.Perm U)
    {C D : ContCtx GF} {T V : TypeCtx GF} (continuations : ContCtxIncl E C D)
    (resources : TypeCtxIncl E L T V) (e : Expr) :
    typedBody E U D V e ⊢ typedBody E L C T e :=
  .trans (typed_body_llctx_permut E lifetimes D V e)
    (typed_body_mono E L continuations resources e)

/-- Compose frozen nonrecursive introduction with contravariant continuation
consequence. Each actual argument vector supplies its own offered and expected
resources, at the continuation's entry lifetime context. -/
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
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_cont_norec_consequence E entryL bodyL C T expected offered
    name params cont body closedCont closedBody inputs

/-- Recursive continuation introduction with pointwise input conversion.
The body gets the same advertised self contract under the frozen box, and
the recursive continuation is established only by the guarded rule. -/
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
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_cont_consequence E entryL bodyL C T expected offered
    name params cont body closedCont closedBody inputs

/-- Frozen [`type_jump`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L11-26).
Each argument denotes the corresponding value in the entry’s vector,
with the exact input context established by type-context inclusion. -/
theorem type_jump (E : ExternalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (args : List Expr) (values : Vector Value x.arity) {T : TypeCtx GF}
    (evaluated : List.Forall₂ (fun a v => a.toValue = some v ∨ a = v.toExpr) args values.toList)
    (member : x ∈ C) (inputs : TypeCtxIncl E x.lifetimes T (x.inputs values)) :
    ⊢ typedBody E x.lifetimes C T (.app x.continuation.toExpr args) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_jump E C x args values evaluated member inputs

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
