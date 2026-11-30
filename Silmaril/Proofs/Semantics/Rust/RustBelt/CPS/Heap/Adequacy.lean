module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Races.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Iris Iris.BI Iris.ProgramLogic

variable {GF : BundledGFunctors} [LRustPreG GF]
local bi (IProp GF)

theorem lrust_adequacy {e : Expr} {heap : Heap} {post : Value → Prop} (finite : heap.Finite)
    (hwp : ∀ [LRustG GF], ⊢ WP e {{ v, ⌜post v⌝ }}) :
    adequate .NotStuck e heap (fun v _ => post v) := by
  refine wp_adequacy (GF := GF) .NotStuck e heap post ?_
  intro inst _
  imod Silmaril.Semantics.Rust.RustBelt.CPS.heap_init finite with ⟨%γ, Hheap⟩
  let G : LRustG GF :=
    { invGS := inst, cells := LRustPreG.cells, blocks := LRustPreG.blocks, names := γ }
  imodintro
  iexists (fun σ (_ : List Empty) => @heapCtx GF G σ), (fun _ => iprop(True))
  ihave Hwp := (@hwp G)
  isplitr [Hwp]
  · iunfold heapCtx
    iexact Hheap
  · iexact Hwp

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
