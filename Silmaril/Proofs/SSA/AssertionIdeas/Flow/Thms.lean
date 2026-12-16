module

public import Silmaril.SSA.AssertionIdeas.Flow.Defs

/-! # Failure of Target C for a guard naming one complete heap -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Flow

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Flow
open Silmaril.SSA.AssertionIdeas.Abstract Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB

variable {H S : Type}

private theorem test_seq (P : Set S) (c : Beh S Unit) :
    seq (Ghost.guard P (ret ())) (fun _ => c) = Ghost.guard P c := by
  funext s
  by_cases m : s ∈ P <;> simp [Ghost.guard, ret, seq, m]

theorem run_once (h : H) (view : S → H) (f : Beh S Unit) :
    run h view f once = cut {s | view s = h} f := by
  let P := {s | view s = h}
  change seq (Ghost.guard P (ret ())) (fun _ => seq f fun _ =>
    seq (Ghost.guard P (ret ())) fun _ => ret ()) = cut P f
  simp only [test_seq, cut]

theorem run_twice (h : H) (view : S → H) (f : Beh S Unit) :
    run h view f twice = seq (run h view f once) (fun _ => run h view f once) := by
  rfl

/-- On the named heap there are only three possibilities: fault,
no return or the single unchanged state. Off it there is no return. -/
theorem wp_cut (h : H) (f : Beh H Unit) (R : Unit × H → Prop) (s : H) :
    Catastrophic.wp R (cut {h} f s) ↔
      (s = h → f h ≠ ⊤ ∧ (Out f h () h → R ((), h))) := by
  by_cases e : s = h
  · subst s
    simp only [cut, Ghost.guard, Set.mem_singleton_iff, ite_true, true_implies, seq,
      Catastrophic.wp_bind]
    rw [Catastrophic.wp_iff]
    refine and_congr_right fun _ => ⟨fun ht m => ?_, fun ht => ?_⟩
    · simpa [ret] using ht ((), h) m
    · rintro ⟨⟨⟩, t⟩ m
      by_cases b : t = h
      · subst t
        simpa [ret] using ht m
      · simp [b]
  · simp [cut, Ghost.guard, e]

/-- The action ranges over *all* behaviors, even unsafe or nonlocal
ones. This is schematic validity for exact heap tests. -/
theorem schematic (h : H) (f : Beh H Unit) : run h id f once = run h id f twice := by
  rw [run_twice, run_once]
  change cut {h} f = seq (cut {h} f) (fun _ => cut {h} f)
  funext s
  apply wp_ext
  intro R
  simp only [seq, Catastrophic.wp_bind, wp_cut, true_implies]
  tauto

theorem typed_iff (h : H) (f : Beh H Unit) :
    Equation Set.univ (run h id f once) (run h id f twice) (fun _ => {h}) ↔ f h ≠ ⊤ := by
  rw [← schematic, run_once]
  change Equation Set.univ (cut {h} f) (cut {h} f) _ ↔ _
  constructor
  · intro e
    exact ((wp_cut h f _ h).mp (e.left (Set.mem_univ h)) rfl).1
  · intro ok
    have ht : Set.univ ⊆ raw (cut {h} f) (fun _ => {h}) :=
      fun s _ => (wp_cut h f _ s).mpr fun _ => ⟨ok, fun _ => rfl⟩
    exact ⟨ht, ht, fun _ _ => rfl⟩

/-- A hidden bit preserves every pre/post contract of the visible
identity, with arbitrary immutable parameters and visible frames. -/
theorem toggle_valid {C : Contracts (State.tests H) Action} (valid : Valid C id (inst (ret ()))) :
    Valid C Prod.fst (inst (toggle (H := H))) := by
  intro D A B i u p q ok d s m
  cases i
  have v := valid .step u p q ok d (a := s.1) m
  simpa only [inst, toggle, ret, raw, Set.mem_ofPred_eq, Catastrophic.wp_pure, id_eq] using v

theorem distinguishes (h : H) :
    run h Prod.fst toggle once (h, false) = Catastrophic.pure ((), h, true) ∧
    run h Prod.fst toggle twice (h, false) = Catastrophic.pure ((), h, false) := by
  rw [run_twice, run_once]
  simp [cut, Ghost.guard, seq, ret, toggle]

/-- The §6.4 guard and fix rules cannot derive the schematic
equation, even via intermediate terms with data and loops. -/
theorem not_derivable {C : Contracts (State.tests H) Action} (valid : Valid C id (inst (ret ())))
    (h : H) : ¬ Der C.theory ((symbols h).label once) ((symbols h).label twice) := by
  intro deriv
  let M := State.stateModel Prod.fst (inst (toggle (H := H)))
  have e := sound M (models_posts (toggle_valid valid)) deriv
  have eq := eq_of_heq ((eval_label (symbols h) M once).symm.trans
    ((heq_of_eq e).trans (eval_label (symbols h) M twice)))
  have same : run h Prod.fst toggle once (h, false) = run h Prod.fst toggle twice (h, false) :=
    congrFun (congrFun eq ()) (h, false)
  rw [(distinguishes h).1, (distinguishes h).2] at same
  simp [Catastrophic.pure, Catastrophic.defined] at same

/-- Take the maximal contract collection for a visible skip. Every
interpretation in that class is safe, and the class contains skip. -/
theorem separates_A_C (h : H) :
    Valid (skipContracts H) id (inst (ret ())) ∧
    (∀ f, Valid (skipContracts H) id (inst f) →
      Equation Set.univ (run h id f once) (run h id f twice) (fun _ => {h})) ∧
    ¬ Der (skipContracts H).theory ((symbols h).label once) ((symbols h).label twice) := by
  have ok : Valid (skipContracts H) id (inst (ret ())) := fun _ _ _ _ m => m
  refine ⟨ok, ?_, not_derivable ok h⟩
  intro f hf
  apply (typed_iff h f).mpr
  have adm : (skipContracts H).admits .step (CategoryTheory.CategoryStruct.id Unit)
      Set.univ Set.univ := by
    intro d s _
    exact (Catastrophic.wp_pure _).mpr (Set.mem_univ _)
  exact ((Catastrophic.wp_iff _).mp (hf .step _ _ _ adm () (Set.mem_univ ((), h)))).1

theorem emp_local {L V : Type} : Local (Ghost.guard {Heap.empty (L := L) (V := V)} (ret ())) := by
  apply (local_guard_iff _ _).mpr
  rintro a b _ split rfl
  exact Heap.ext fun l => (split l).elim (fun e => e.1) (fun e => e.2.symm)

/-- Exact empty-heap test, freely varying local action. Only safety
at entry is needed. Add any postcondition schema valid throughout
this class, with no restriction on the intermediate derivation. -/
theorem heap_targetC {L V : Type} (C : Contracts (State.tests (Heap L V)) Action)
    (common : ∀ f : Beh (Heap L V) Unit, Local f → f Heap.empty ≠ ⊤ → Valid C id (inst f)) :
    (∀ f : Beh (Heap L V) Unit, f Heap.empty ≠ ⊤ →
      Equation Set.univ (run Heap.empty id f once) (run Heap.empty id f twice)
        (fun _ => {Heap.empty})) ∧
    ¬ Der C.theory ((symbols Heap.empty).label once) ((symbols Heap.empty).label twice) := by
  have skip : Local (ret () : Beh (Heap L V) Unit) := by
    apply (local_iff _).mpr
    intro Q
    exact Set.Subset.antisymm (by rw [raw_ret]; exact triple_ret Q ()) (wp_subset_raw ..)
  exact ⟨fun f ok => (typed_iff Heap.empty f).mpr ok,
    not_derivable (common _ skip (Catastrophic.pure_ne_top _)) Heap.empty⟩

end Silmaril.Proofs.SSA.AssertionIdeas.Flow
