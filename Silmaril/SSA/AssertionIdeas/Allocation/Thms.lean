module

public import Silmaril.SSA.AssertionIdeas.Allocation.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Allocation.Thms

/-! # Why fresh address choice breaks bare equational framing -/

public section
namespace Silmaril.SSA.AssertionIdeas.Allocation

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Allocation
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB _root_.SSA.SepAlg

variable {H X L V : Type} [DecidableEq L]

theorem choose_exact [_root_.SSA.SepAlg H] (P : Set H) : Exact P (Ghost.choose X) :=
  Proofs.SSA.AssertionIdeas.Allocation.choose_exact P

/-- Krishnaswami's exact §4.4 equation, at the empty heap. -/
theorem temporary_eq_any (v : V) :
    Equation {Heap.empty} (Heap.temporary (L := L) v) (Ghost.choose L) (fun _ => {Heap.empty}) :=
  Proofs.SSA.AssertionIdeas.Allocation.temporary_eq_any v

/-- Already the single cell at address 5 in the note suffices. -/
theorem temporary_ne_any (a : L) (v u : V) (Q : Post (Heap L V) L) :
    ¬ Equation (star {Heap.empty} {Heap.cell a u}) (Heap.temporary v) (Ghost.choose L) Q :=
  Proofs.SSA.AssertionIdeas.Allocation.temporary_ne_any a v u Q

theorem straight (b : Bool) :
    Silmaril.SSA.AssertionCompleteness.fragment False (fun _ => True) (sample b) :=
  Proofs.SSA.AssertionIdeas.Allocation.straight b

theorem sample_run (b : Bool) (γ : data.spec.Env ctx) :
    data.spec.run (sample b) γ .unit =
      seq (Heap.temporary γ.2) (fun l => ret (if b then Nat.pred l else l)) :=
  Proofs.SSA.AssertionIdeas.Allocation.sample_run b γ

theorem original : Relative data.spec (sample false) (sample true) pre post :=
  Proofs.SSA.AssertionIdeas.Allocation.original

/-- The same framed heap admits result 5 via the predecessor of 6. -/
theorem distinguishes (v : Nat) :
    data.spec.run (sample false) (.unit, v) .unit (Heap.cell 5 0) ≠
      data.spec.run (sample true) (.unit, v) .unit (Heap.cell 5 0) :=
  Proofs.SSA.AssertionIdeas.Allocation.distinguishes v

/-- This rules out every frame-sound schema set, even if its *framed*
extensionality rule is enabled. -/
theorem incomplete {G : data.spec.Schemas} (laws : data.spec.Models G) (ext : Bool) :
    ¬ data.spec.Proves G ext (sample false) (sample true) pre post :=
  Proofs.SSA.AssertionIdeas.Allocation.incomplete laws ext

/-- Target B fails for the four heap rules with ordinary congruence.
Target D derives this very equation with the bare extensionality rule. -/
theorem separates_B_D :
    ¬ data.spec.Proves (HeapTheory.Law data) false (sample false) (sample true) pre post ∧
      Derives data.spec (HeapTheory.Law data) (sample false) (sample true) pre post :=
  Proofs.SSA.AssertionIdeas.Allocation.separates_B_D

end Silmaril.SSA.AssertionIdeas.Allocation
