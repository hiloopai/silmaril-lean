module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Batteries.Data.List.Basic

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed
open Borrow (LocalLifetimeIncl)
open Shared.UniqueRef (packedUniqueRef)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`lctx_lft_alive_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L255-264).
Lend at the new lifetime and compose both closing wands at the caller mask. -/
theorem lctx_lft_alive_incl (E : ExternalCtx) (L : LocalCtx) {κ target : Lft}
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (incl : LocalLifetimeIncl (GF := GF) E L κ target) :
    LocalLifetimeAlive (GF := GF) E L target :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_alive_incl E L alive incl

/-- Frozen [`elctx_sat_nil`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L273-277). -/
theorem elctx_sat_nil (E : ExternalCtx) (L : LocalCtx) : ExternalCtxSat (GF := GF) E L [] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.elctx_sat_nil E L

/-- Frozen [`elctx_sat_lft_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L279-288). -/
theorem elctx_sat_lft_incl (E : ExternalCtx) (L : LocalCtx) (tail : ExternalCtx) {κ target : Lft}
    (head : LocalLifetimeIncl (GF := GF) E L κ target) (rest : ExternalCtxSat (GF := GF) E L tail) :
    ExternalCtxSat (GF := GF) E L ((κ, target) :: tail) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.elctx_sat_lft_incl E L tail head rest

/-- Build external context satisfaction by deriving each edge at the same local fraction. -/
theorem external_sat_of_inclusions (E : ExternalCtx) (L : LocalCtx) (target : ExternalCtx)
    (edges : ∀ edge ∈ target, LocalLifetimeIncl (GF := GF) E L edge.1 edge.2) :
    ExternalCtxSat (GF := GF) E L target :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.external_sat_of_inclusions E L target edges

/-- Replace both endpoints of the selected external edges using the
frozen contextual inclusion congruence, then build the new environment. -/
theorem external_sat_map_lifetime_eq (E : ExternalCtx) (L : LocalCtx) (edges : ExternalCtx) (rename : Lft → Lft)
    (known : ∀ edge ∈ edges, LocalLifetimeIncl (GF := GF) E L edge.1 edge.2)
    (equal : ∀ edge ∈ edges, LocalLifetimeEq (GF := GF) E L edge.1 (rename edge.1) ∧
      LocalLifetimeEq (GF := GF) E L edge.2 (rename edge.2)) :
    ExternalCtxSat (GF := GF) E L (edges.map fun (κ, target) => (rename κ, rename target)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.external_sat_map_lifetime_eq E L edges rename known equal

/-- Run a body under satisfied external edges while passing its
complete local context and both resource contexts to the same code. -/
theorem typed_body_external_sat (E F : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (sat : ExternalCtxSat (GF := GF) E L F) (e : Expr) :
    typedBody F L C T e ⊢ typedBody E L C T e :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_external_sat E F L C T sat e

/-- Frozen [`tctx_incl_app`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L185-192).
Run the two component updates in order with the same local fraction. -/
theorem tctx_incl_app (E : ExternalCtx) (L : LocalCtx) {T U V W : TypeCtx GF}
    (left : TypeCtxIncl E L T U) (right : TypeCtxIncl E L V W) :
    TypeCtxIncl E L (T ++ V) (U ++ W) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_app E L left right

/-- Lift per-entry conversions to ordered linear contexts of arbitrary length. -/
theorem tctx_incl_forall₂ (E : ExternalCtx) (L : LocalCtx) {T U : TypeCtx GF}
    (entries : List.Forall₂ (fun t u => TypeCtxIncl E L [t] [u]) T U) :
    TypeCtxIncl E L T U :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_forall₂ E L entries

/-- A blocked entry can change its death index by a checked inclusion.
When the new index dies, transport death in the reverse direction and
invoke the original recovery wand at the same evaluated path. -/
theorem tctx_incl_blocked_lifetime (E : ExternalCtx) (L : LocalCtx) (p : Expr) (own : Ownership GF) {κ target : Lft}
    (incl : LocalLifetimeIncl (GF := GF) E L κ target) :
    TypeCtxIncl E L [.blocked p κ own] [.blocked p target own] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_blocked_lifetime E L p own incl

/-- Use the frozen [`uniq_mono`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L48-67)
on the same packed pointee at a hasty path. -/
theorem tctx_incl_unique_lifetime (E : ExternalCtx) (L : LocalCtx) (p : Expr) (ty : PackedType GF)
    {source target : Lft} (incl : LocalLifetimeIncl (GF := GF) E L target source) :
    TypeCtxIncl E L [.hasty p (packedUniqueRef source ty).own] [.hasty p (packedUniqueRef target ty).own] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_unique_lifetime E L p ty incl

/-- Use frozen [`shr_mono`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L24-42)
with lifetime and pointee covariance at a hasty path. -/
theorem tctx_incl_shared_lifetime (E : ExternalCtx) (L : LocalCtx) (p : Expr) (source target : PackedType GF)
    {κ κ' : Lft} (incl : LocalLifetimeIncl (GF := GF) E L κ' κ) (pointee : subtype E L source target) :
    TypeCtxIncl E L [.hasty p (sharedRef κ source).own] [.hasty p (sharedRef κ' target).own] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_incl_shared_lifetime E L p source target incl pointee

/-- The frozen [local resource witness](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L43-47)
forces each parent atom to occur in the declared lifetime. -/
theorem local_singleton_parent_atom (q : Qp) (κ parent : Lft) (atom : AtomicLft)
    (member : atom ∈ parent) :
    localLifetimeAt (GF := GF) q κ [parent] ⊢ ⌜atom ∈ κ⌝ :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.local_singleton_parent_atom q κ parent atom member

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
