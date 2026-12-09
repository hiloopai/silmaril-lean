module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Context

/-!
Frozen [`type_context.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v)
(SHA-256 `6b460831ab51b183ab61862e9842276015ee5c2cb2927d5fe15336f57237158b`)
and [`programs.v:111–147`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L111-147).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std
open ProgramLogic

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Fraction one recovers the local context used by the program judgments. -/
theorem local_ctx_at_one (L : LocalCtx) : localCtxAt (GF := GF) 1 L = localCtx L :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.local_ctx_at_one L

/-- Source `wp_eval_path`. Every successful evaluation in `evalPath` runs
to the indicated CPS value at the caller mask. -/
theorem wp_eval_path (E : CoPset) (p : Expr) (v : Value) (eval : evalPath p = some v) :
    ⊢ WP p @ E {{ w, ⌜w = v⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_eval_path E p v eval

/-- Lift a deterministic, heap-preserving head step without spawned threads. -/
theorem wp_pure_head {E : CoPset} {e result : Expr} {post : Value → IProp GF}
    (step : ∀ heap, HeadStep e heap result heap [])
    (det : ∀ {heap r next children}, HeadStep e heap r next children →
      next = heap ∧ r = result ∧ children = []) :
    (▷ WP result @ E {{ post }}) ⊢ WP e @ E {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_pure_head step det

/-- Bind a single evaluation-context item at the caller's mask. -/
theorem wp_bind_item {E : CoPset} (frame : ContextItem) {e whole : Expr}
    (fills : frame.fill e = whole) (post : Value → IProp GF) :
    WP e @ E {{ v, WP (frame.fill v.toExpr) @ E {{ post }} }} ⊢ WP whole @ E {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_bind_item frame fills post

/-- Source `tctx_hasty_val'`, used to return ownership at the original path. -/
theorem tctx_hasty_val' (tid : NaInvPoolName) (p : Expr) (v : Value) (own : Ownership GF)
    (eval : evalPath p = some v) :
    typeCtxEntry tid (.hasty p own) ⊣⊢ own tid [v] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_hasty_val' tid p v own eval

/-- Source `wp_hasty`. Evaluate the path from its hasty entry and pass the
evaluation fact and singleton ownership to the continuation. -/
theorem wp_hasty (E : CoPset) (tid : NaInvPoolName) (p : Expr) (own : Ownership GF)
    (post : Value → IProp GF) :
    ⊢ typeCtxEntry tid (.hasty p own) -∗
      (∀ v : Value, ⌜evalPath p = some v⌝ -∗ own tid [v] -∗ post v) -∗
      WP p @ E {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_hasty E tid p own post

/-- Split an interpreted context at a concrete list boundary. -/
theorem type_ctx_append (tid : NaInvPoolName) (T U : TypeCtx GF) :
    typeCtx tid (T ++ U) ⊣⊢ typeCtx tid T ∗ typeCtx tid U :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_ctx_append tid T U

/-- Exact rearrangement is a semantic context inclusion. -/
theorem tctx_incl_perm (E : ExternalCtx) (L : LocalCtx) {T U : TypeCtx GF}
    (perm : T.Perm U) : TypeCtxIncl E L T U :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_perm E L perm

/-- Compose semantic context inclusions while returning the original local fraction. -/
theorem tctx_incl_trans (E : ExternalCtx) (L : LocalCtx) {T U V : TypeCtx GF}
    (first : TypeCtxIncl E L T U) (second : TypeCtxIncl E L U V) : TypeCtxIncl E L T V :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_trans E L first second

/-- Preserve the exact suffix of a context inclusion. -/
theorem tctx_incl_frame_r (E : ExternalCtx) (L : LocalCtx) (frame : TypeCtx GF) {T U : TypeCtx GF}
    (incl : TypeCtxIncl E L T U) : TypeCtxIncl E L (T ++ frame) (U ++ frame) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_frame_r E L frame incl

/-- Frame a single unchanged entry before a type-context inclusion. -/
theorem tctx_incl_cons (E : ExternalCtx) (L : LocalCtx) (entry : TypeCtxEntry GF) {T U : TypeCtx GF}
    (incl : TypeCtxIncl E L T U) : TypeCtxIncl E L (entry :: T) (entry :: U) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_cons E L entry incl

/-- Source `tctx_extract_hasty_here_eq`. Select the head entry at the same
path and ownership. -/
theorem tctx_extract_hasty_here_eq (E : ExternalCtx) (L : LocalCtx)
    (p p' : Expr) (own : Ownership GF) (rest : TypeCtx GF) (eq : p = p') :
    TypeCtxExtractHasty E L p own (.hasty p' own :: rest) rest :=
  eq ▸ tctx_incl_perm E L (List.Perm.refl _)

/-- Source `tctx_extract_hasty_further`. Skip one entry, preserving it in the
residual context regardless of whether it is hasty or blocked. -/
theorem tctx_extract_hasty_further (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) {T rest : TypeCtx GF} (x : TypeCtxEntry GF)
    (extract : TypeCtxExtractHasty E L p own T rest) :
    TypeCtxExtractHasty E L p own (x :: T) (x :: rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_hasty_further E L p own x extract

/-- Source [`copy_tctx_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L204-206).
The `Copy` ownership field permits two hasty entries at the same path. -/
theorem copy_tctx_incl (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (copy : OwnershipCopy own) :
    TypeCtxIncl E L [.hasty p own] [.hasty p own, .hasty p own] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.copy_tctx_incl E L p own copy

/-- The reflexive-subtype case of source
[`tctx_extract_hasty_here_copy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L233-240).
The extracted entry uses the same ownership as the retained entry. -/
theorem tctx_extract_hasty_here_copy (E : ExternalCtx) (L : LocalCtx) (p p' : Expr)
    (own : Ownership GF) (rest : TypeCtx GF) (eq : p = p') (copy : OwnershipCopy own) :
    TypeCtxExtractHasty E L p own (.hasty p' own :: rest) (.hasty p' own :: rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_hasty_here_copy E L p p' own rest eq copy

/-- Source [`copy_elem_of_tctx_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L208-215).
Copy a hasty entry from any position while retaining the original context in order. -/
theorem copy_elem_of_tctx_incl (E : ExternalCtx) (L : LocalCtx) (T : TypeCtx GF) (p : Expr)
    (own : Ownership GF) (copy : OwnershipCopy own) (mem : .hasty p own ∈ T) :
    TypeCtxIncl E L T (.hasty p own :: T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.copy_elem_of_tctx_incl E L T p own copy mem

/-- The ownership projection of source
[`subtype_tctx_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L217-223).
Convert the ownership of the same evaluated value and return the local
context at the caller's fraction. -/
theorem subtype_tctx_incl (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (source target : Ownership GF) {sourceSize targetSize : Nat}
    (sub : OwnershipSubtype E L source target sourceSize targetSize) :
    TypeCtxIncl E L [.hasty p source] [.hasty p target] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.subtype_tctx_incl E L p source target sub

/-- The ownership projection of source
[`tctx_extract_hasty_here`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L241-245).
Consume the source entry and extract the converted entry. -/
theorem tctx_extract_hasty_here (E : ExternalCtx) (L : LocalCtx) (p p' : Expr)
    (source target : Ownership GF) {sourceSize targetSize : Nat} (rest : TypeCtx GF)
    (eq : p = p') (sub : OwnershipSubtype E L source target sourceSize targetSize) :
    TypeCtxExtractHasty E L p target (.hasty p' source :: rest) rest :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_hasty_here E L p p' source target rest eq sub

/-- The ownership projection of source
[`tctx_extract_hasty_here_copy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L233-240).
Copy the source entry, then convert the extracted copy and retain the original. -/
theorem tctx_extract_hasty_here_copy_subtype (E : ExternalCtx) (L : LocalCtx) (p p' : Expr)
    (source target : Ownership GF) {sourceSize targetSize : Nat} (rest : TypeCtx GF)
    (eq : p = p') (copy : OwnershipCopy source)
    (sub : OwnershipSubtype E L source target sourceSize targetSize) :
    TypeCtxExtractHasty E L p target (.hasty p' source :: rest) (.hasty p' source :: rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_hasty_here_copy_subtype
    E L p p' source target rest eq copy sub

/-- Iterate `tctx_extract_hasty_further` over a prefix, preserving every
skipped entry in the residual context in its original order. -/
theorem tctx_extract_hasty_frame (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (front : TypeCtx GF) {T rest : TypeCtx GF}
    (extract : TypeCtxExtractHasty E L p own T rest) :
    TypeCtxExtractHasty E L p own (front ++ T) (front ++ rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_hasty_frame E L p own front extract

theorem tctx_extract_ctx_nil (E : ExternalCtx) (L : LocalCtx) (T : TypeCtx GF) :
    TypeCtxExtractCtx E L [] T T := tctx_incl_perm E L (List.Perm.refl _)

/-- Source `tctx_extract_ctx_hasty`. Extract one hasty entry, then extract the
remaining instruction inputs from the intermediate context. -/
theorem tctx_extract_ctx_hasty (E : ExternalCtx) (L : LocalCtx) (p : Expr) (own : Ownership GF)
    {input T middle rest : TypeCtx GF}
    (head : TypeCtxExtractHasty E L p own T middle)
    (tail : TypeCtxExtractCtx E L input middle rest) :
    TypeCtxExtractCtx E L (.hasty p own :: input) T rest :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_ctx_hasty E L p own head tail

theorem tctx_extract_ctx_perm (E : ExternalCtx) (L : LocalCtx) {input T rest : TypeCtx GF}
    (perm : T.Perm (input ++ rest)) : TypeCtxExtractCtx E L input T rest :=
  tctx_incl_perm E L perm

/-- The type-context component of source `typed_body_mono`. This also lets a
consumer permute the instruction results back into its required order. -/
theorem typed_body_tctx_incl (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    {T U : TypeCtx GF} (incl : TypeCtxIncl E L T U) (e : Expr) :
    typedBody E L C U e ⊢ typedBody E L C T e :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_tctx_incl E L C incl e

/-- Source `type_let`. Apply semantic extraction before the instruction, then
prepend its results to the residual context for the substituted body. -/
theorem type_let (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest input : TypeCtx GF) (output : Value → TypeCtx GF) (x : Binder) (rhs e : Expr)
    (closed : e.Closed (Binder.names [x])) (instr : ⊢ typedInstruction E L input rhs output)
    (extract : TypeCtxExtractCtx E L input T rest) :
    (∀ v : Value, typedBody E L C (output v ++ rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x rhs e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_let E L C T rest input output x rhs e closed instr extract

/-- Source `type_seq` sequences an instruction whose result context is constant. -/
theorem type_seq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest input output : TypeCtx GF) (rhs e : Expr) (closed : e.Closed [])
    (instr : ⊢ typedInstruction E L input rhs (fun _ => output))
    (extract : TypeCtxExtractCtx E L input T rest) :
    typedBody E L C (output ++ rest) e ⊢ typedBody E L C T (Expr.letIn .anon rhs e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_seq E L C T rest input output rhs e closed instr extract

/-- Source `type_path_instr` evaluates a hasty entry and returns ownership
at the resulting value path. -/
theorem type_path_instr (E : ExternalCtx) (L : LocalCtx) (p : Expr) (own : Ownership GF) :
    ⊢ typedInstruction E L [.hasty p own] p (fun v => [.hasty v.toExpr own]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_path_instr E L p own

/-- Source [`type_letpath`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L177-190).
Extract a hasty path, evaluate it, and restore its ownership at the bound
value in front of the residual context. -/
theorem type_letpath (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (own : Ownership GF) (x : Binder) (e : Expr)
    (closed : e.Closed (Binder.names [x])) (extract : TypeCtxExtractHasty E L p own T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr own :: rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x p e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_letpath E L C T rest p own x e closed extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
