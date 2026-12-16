module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Exterior

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

variable {T U U' : Table A} {I : Finset A} {g' : Resources A} {m : Pool.Lbl A (Heap A) (Std.Fml A)}

private theorem del_move (h : EAct sem U g m U' g') (hn : m.lockOf ≠ some a) :
    EAct sem (U.lkDel a) g m (U'.lkDel a) g' := by
  cases h with
  | fork i F h hr => exact .fork _ _ (h.lkSet hn none).1 hr
  | stop i F p hj he h => exact .stop _ _ _ hj he (h.lkSet hn none).1
  | gone i F p hj he hm => exact .gone _ _ _ hj he hm
  | node hp h => exact .node hp (h.lkSet hn none).1

omit [Infinite A] in
private theorem without (h : Exterior U T a (insert i I)) : Exterior (U.thDel i) T a I := by
  refine ⟨h.lock, h.locks, fun j hj => h.hidden j (Finset.mem_insert_of_mem hj), fun j hj => ?_⟩
  by_cases eq : j = i
  · subst j
    exact (h.hidden _ (Finset.mem_insert_self ..)).trans (FMap.val_erase_self ..).symm
  · exact (h.handles j (by simp [eq, hj])).trans (FMap.val_erase_of_ne _ eq).symm

omit [Infinite A] in
private theorem with_id (h : Exterior (U.thDel i) T a I) (hi : i ∉ I) :
    Exterior U T a (insert i I) := by
  refine ⟨h.lock, h.locks, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h'
    · exact (h.handles _ hi).trans (FMap.val_erase_self ..)
    · exact h.hidden _ h'
  · intro j hj
    simp only [Finset.mem_insert, not_or] at hj
    exact (h.handles _ hj.2).trans (FMap.val_erase_of_ne _ hj.1)

/-- Project an environment table move past every private entry. -/
theorem Exterior.move (h : Exterior U T a I) (act : EAct sem U g m U' g')
    (ha : m.lockOf ≠ some a) (hi : ∀ i ∈ I, m.thrOf ≠ some i) :
    ∃ T', EAct sem T g m T' g' ∧ Exterior U' T' a I := by
  induction I using Finset.induction generalizing U U' with
  | empty =>
    rw [← h.done]
    exact ⟨U'.lkDel a, del_move act ha, FMap.val_erase_self ..,
      fun _ hn => FMap.val_erase_of_ne _ hn, by simp, fun _ _ => rfl⟩
  | insert i I hi' ih =>
    obtain ⟨T', hm, h'⟩ := ih (without h) (act.thSet (hi i (Finset.mem_insert_self ..)) none).1
      (fun j hj => hi j (Finset.mem_insert_of_mem hj))
    exact ⟨T', hm, with_id h' hi'⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
