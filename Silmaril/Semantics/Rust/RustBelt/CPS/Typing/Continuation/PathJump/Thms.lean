module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Continuation.PathJump

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- Evaluate the actual path arguments before the frozen value jump.
An existing hasty entry certifies evaluation while retaining its ownership
for the instantiated input inclusion. -/
theorem type_jump_paths (E : ExternalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (paths : Vector Expr x.arity) {T : TypeCtx GF}
    (known : ∀ i : Fin x.arity,
      (∃ v : Value, evalPath paths[i.val] = some v) ∨ (∃ own, .hasty paths[i.val] own ∈ T))
    (member : x ∈ C)
    (inputs : ∀ values : Vector Value x.arity, (∀ i : Fin x.arity, evalPath paths[i.val] = some values[i.val]) →
      TypeCtxIncl E x.lifetimes T (x.inputs values)) :
    ⊢ typedBody E x.lifetimes C T (.app x.continuation.toExpr paths.toList) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_jump_paths E C x paths known member inputs

/-- A path jump can reorder the full local context to the target's entry order.
Resource inclusion is checked at entry, on the vector that actually evaluates. -/
theorem type_jump_paths_permute (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (paths : Vector Expr x.arity) {T : TypeCtx GF} (lifetimes : L.Perm x.lifetimes)
    (known : ∀ i : Fin x.arity,
      (∃ v : Value, evalPath paths[i.val] = some v) ∨ (∃ own, .hasty paths[i.val] own ∈ T))
    (member : x ∈ C)
    (inputs : ∀ values : Vector Value x.arity, (∀ i : Fin x.arity, evalPath paths[i.val] = some values[i.val]) →
      TypeCtxIncl E x.lifetimes T (x.inputs values)) :
    ⊢ typedBody E L C T (.app x.continuation.toExpr paths.toList) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_jump_paths_permute E L C x paths lifetimes
    known member inputs

/-- Compose frozen `type_let` and `type_jump` through the instruction's actual
result. Both the available resources and the target demand may select different
contexts at different values. The residual frame is threaded in its original order. -/
theorem type_let_jump (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (target : ContCtxEntry GF)
    (T input rest : TypeCtx GF) (output : Value → TypeCtx GF)
    (binder : Binder) (rhs : Expr) (paths : Vector Expr target.arity)
    (closed : (Expr.app target.continuation.toExpr paths.toList).Closed (Binder.names [binder]))
    (instruction : ⊢ typedInstruction E L input rhs output)
    (extract : TypeCtxExtractCtx E L input T rest)
    (lifetimes : L.Perm target.lifetimes) (member : target ∈ C)
    (known : ∀ v (i : Fin target.arity),
      let path := Expr.substBinder binder v.toExpr paths[i.val]
      (∃ w : Value, evalPath path = some w) ∨ (∃ own, .hasty path own ∈ output v ++ rest))
    (inputs : ∀ v (args : Vector Value target.arity),
      (∀ i : Fin target.arity, evalPath (Expr.substBinder binder v.toExpr paths[i.val]) = some args[i.val]) →
      TypeCtxIncl E target.lifetimes (output v ++ rest) (target.inputs args)) :
    ⊢ typedBody E L C T (.letIn binder rhs (.app target.continuation.toExpr paths.toList)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_let_jump E L C target T input rest output binder rhs
    paths closed instruction extract lifetimes member known inputs

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
