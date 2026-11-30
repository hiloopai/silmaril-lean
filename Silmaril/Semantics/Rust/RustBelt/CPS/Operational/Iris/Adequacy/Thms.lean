module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Races.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Adequacy

/-!
[Frozen `adequacy.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/adequacy.v)
(SHA-256 `665bcc0016852d04d5ee75a4d34379af36dcbcd19aa13df107042ed247584cbc`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Iris Iris.BI Iris.ProgramLogic

variable {GF : BundledGFunctors} [LRustPreG GF]
local bi (IProp GF)

/-- A WP at every allocation of λRust ghost state gives all-schedule safety
and the pure result postcondition. The initial concrete heap has finite support. -/
theorem lrust_adequacy {e : Expr} {heap : Heap} {post : Value → Prop} (finite : heap.Finite)
    (hwp : ∀ [LRustG GF], ⊢ WP e {{ v, ⌜post v⌝ }}) :
    adequate .NotStuck e heap (fun v _ => post v) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.lrust_adequacy finite hwp

theorem lrust_adequate_nonracing {e : Expr} {heap : Heap} {post : Value → Prop} (finite : heap.Finite)
    (hwp : ∀ [LRustG GF], ⊢ WP e {{ v, ⌜post v⌝ }})
    {reached : Config} (reach : Reaches ([e], heap) reached) :
    NonracingThreadpool reached.1 reached.2 :=
  adequate_nonracing (lrust_adequacy finite hwp) reach

end Silmaril.Semantics.Rust.RustBelt.CPS
