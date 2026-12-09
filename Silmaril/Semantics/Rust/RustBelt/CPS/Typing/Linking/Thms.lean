module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Linking.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Linking

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Use separately proved frozen `typed_val` instances to fill an ordered
prefix of a body context. The client supplies its existing frame `T`, local
lifetime resources, continuation context, and thread pool. -/
theorem typed_body_link_values (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (e : Expr) (imports : List (Value × Ownership GF))
    (typed : ∀ entry ∈ imports, TypedVal entry.1 entry.2) :
    typedBody E L C (valueImportCtx imports ++ T) e ⊢ typedBody E L C T e :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_link_values E L C T e imports typed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
