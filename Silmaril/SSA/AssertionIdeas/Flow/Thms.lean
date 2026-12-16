module

public import Silmaril.SSA.AssertionIdeas.Flow.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Flow.Thms

/-! # Failure of Target C for a guard naming one complete heap -/

public section
namespace Silmaril.SSA.AssertionIdeas.Flow

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Flow
open Silmaril.SSA.AssertionIdeas.Abstract Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB

variable {H S : Type}

theorem run_once (h : H) (view : S → H) (f : Beh S Unit) :
    run h view f once = cut {s | view s = h} f :=
  Proofs.SSA.AssertionIdeas.Flow.run_once h view f

theorem run_twice (h : H) (view : S → H) (f : Beh S Unit) :
    run h view f twice = seq (run h view f once) (fun _ => run h view f once) :=
  Proofs.SSA.AssertionIdeas.Flow.run_twice h view f

/-- On the named heap there are only three possibilities: fault,
no return or the single unchanged state. Off it there is no return. -/
theorem wp_cut (h : H) (f : Beh H Unit) (R : Unit × H → Prop) (s : H) :
    Catastrophic.wp R (cut {h} f s) ↔
      (s = h → f h ≠ ⊤ ∧ (Out f h () h → R ((), h))) :=
  Proofs.SSA.AssertionIdeas.Flow.wp_cut h f R s

/-- The action ranges over *all* behaviors, even unsafe or nonlocal
ones. This is schematic validity for exact heap tests. -/
theorem schematic (h : H) (f : Beh H Unit) : run h id f once = run h id f twice :=
  Proofs.SSA.AssertionIdeas.Flow.schematic h f

theorem typed_iff (h : H) (f : Beh H Unit) :
    Equation Set.univ (run h id f once) (run h id f twice) (fun _ => {h}) ↔ f h ≠ ⊤ :=
  Proofs.SSA.AssertionIdeas.Flow.typed_iff h f

/-- A hidden bit preserves every pre/post contract of the visible
identity, with arbitrary immutable parameters and visible frames. -/
theorem toggle_valid {C : Contracts (State.tests H) Action} (valid : Valid C id (inst (ret ()))) :
    Valid C Prod.fst (inst (toggle (H := H))) :=
  Proofs.SSA.AssertionIdeas.Flow.toggle_valid valid

theorem distinguishes (h : H) :
    run h Prod.fst toggle once (h, false) = Catastrophic.pure ((), h, true) ∧
    run h Prod.fst toggle twice (h, false) = Catastrophic.pure ((), h, false) :=
  Proofs.SSA.AssertionIdeas.Flow.distinguishes h

/-- The §6.4 guard and fix rules cannot derive the schematic
equation, even via intermediate terms with data and loops. -/
theorem not_derivable {C : Contracts (State.tests H) Action} (valid : Valid C id (inst (ret ())))
    (h : H) : ¬ Der C.theory ((symbols h).label once) ((symbols h).label twice) :=
  Proofs.SSA.AssertionIdeas.Flow.not_derivable valid h

/-- Take the maximal contract collection for a visible skip. Every
interpretation in that class is safe, and the class contains skip. -/
theorem separates_A_C (h : H) :
    Valid (skipContracts H) id (inst (ret ())) ∧
    (∀ f, Valid (skipContracts H) id (inst f) →
      Equation Set.univ (run h id f once) (run h id f twice) (fun _ => {h})) ∧
    ¬ Der (skipContracts H).theory ((symbols h).label once) ((symbols h).label twice) :=
  Proofs.SSA.AssertionIdeas.Flow.separates_A_C h

theorem emp_local {L V : Type} : Local (Ghost.guard {Heap.empty (L := L) (V := V)} (ret ())) :=
  Proofs.SSA.AssertionIdeas.Flow.emp_local

/-- Exact empty-heap test, freely varying local action. Only safety
at entry is needed. Add any postcondition schema valid throughout
this class, with no restriction on the intermediate derivation. -/
theorem heap_targetC {L V : Type} (C : Contracts (State.tests (Heap L V)) Action)
    (common : ∀ f : Beh (Heap L V) Unit, Local f → f Heap.empty ≠ ⊤ → Valid C id (inst f)) :
    (∀ f : Beh (Heap L V) Unit, f Heap.empty ≠ ⊤ →
      Equation Set.univ (run Heap.empty id f once) (run Heap.empty id f twice)
        (fun _ => {Heap.empty})) ∧
    ¬ Der C.theory ((symbols Heap.empty).label once) ((symbols Heap.empty).label twice) :=
  Proofs.SSA.AssertionIdeas.Flow.heap_targetC C common

end Silmaril.SSA.AssertionIdeas.Flow
