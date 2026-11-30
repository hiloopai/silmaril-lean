module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Soundness

/-!
Frozen [`soundness.v`, lines 11–70](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v#L11-70)
(SHA-256 `cb77d69baed0df2078d8a5cc00ede727c7f2109c4f4a0d09fbf26233ec471940`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors}
local bi (IProp GF)

/-- Install the recursive lifetime context and allocate the initial thread's
non-atomic invariant token in an existing heap and invariant model. -/
theorem type_init [LRustG GF] [TypeResources GF] (E : CoPset) :
    ⊢ |={E}=> ∃ γa γ,
      letI : TypeG GF := TypeG.withLifetimes γa γ
      iprop(lftCtx ∗ ∃ tid, NonAtomicInvariant.own tid ⊤) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_init E

/-- A closed unary recursive application takes a β-step before requiring its
substituted body's WP. -/
theorem wp_rec_one [LRustG GF] (self param : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [self, param])) (arg : Value) (post : Value → IProp GF) :
    (▷ WP (unaryBody self param body arg) {{ post }}) ⊢
      WP (Expr.app (Value.recursive self [param] body closed).toExpr [arg.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_rec_one self param body closed arg post

/-- The actual unary exit lambda inhabits the continuation context for `main_type`. -/
theorem exit_cont [TypeG GF] (κ : Lft) (tid : NaInvPoolName) :
    ⊢ mainCont (GF := GF) κ exitCont tid :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.exit_cont κ tid

/-- Eliminate semantic value typing at the program's entry call. -/
theorem typed_main_entry_wp [TypeG GF] {main : Value} (typed : TypedMain (GF := GF) main)
    (tid : NaInvPoolName) :
    lftCtx ∗ NonAtomicInvariant.own tid ⊤ ⊢ WP (entry main) {{ _v, ⌜True⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_main_entry_wp typed tid

/-- General preG form of the direct soundness theorem for the restricted main type,
using the operational adequacy and race theorems for CPS λRust. -/
theorem type_soundness [TypePreG GF] {main : Value}
    (typed : ∀ [TypeG GF], TypedMain (GF := GF) main)
    {reached : Config} (reach : Reaches ([entry main], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_soundness typed reach

/-- Soundness when the program uses only the ghost functors of `typeSigma`. -/
theorem type_soundness_closed {main : Value}
    (typed : ∀ [TypeG typeSigma], TypedMain (GF := typeSigma) main)
    {reached : Config} (reach : Reaches ([entry main], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  type_soundness typed reach

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
