module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.WorkerStep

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

abbrev handle (l a i : A) := hdl (Heap A) i (half a (occupied l))
abbrev again (l a i : A) := spawn l a (occupied l) (fun j => joinN i (joinN j (finish l a)))

/-- Outstanding children include those that have already stopped but
have not yet been joined. The count includes previously joined children. -/
inductive Phase (σ : Config A) (l a t : A) (k : Count A) : Finset A → Prop
  | first : k.1 = 0 → σ.pool.val t = some (parallel l a (occupied l), full a (occupied l)) →
      Phase σ l a t k ∅
  | second {i p} : i ≠ t → σ.pool.val t = some (again l a i, p) →
      Join (share a (occupied l)) (handle l a i) p → Worker σ l a i k k.1 →
      Phase σ l a t k {i}
  | both {i j p u v} : i ≠ t → j ≠ t → i ≠ j →
      σ.pool.val t = some (joinN i (joinN j (finish l a)), p) →
      Join (handle l a i) (handle l a j) p →
      Worker σ l a i k u → Worker σ l a j k v → k.1 = u+v → Phase σ l a t k {i, j}
  | last {j p v} : j ≠ t → σ.pool.val t = some (joinN j (finish l a), p) →
      Join (share a (occupied l)) (handle l a j) p → Worker σ l a j k v →
      k.1 = 1+v → Phase σ l a t k {j}
  | finish : k.1 = 2 → σ.pool.val t = some (N8.finish l a, full a (occupied l)) →
      Phase σ l a t k ∅

def Covers (σ : Config A) (t : A) (I : Finset A) : Prop :=
  ∀ s, s ≠ t → s ∉ I → σ.pool.val s = none

def Active (σ : Config A) (l t : A) : Prop :=
  ∃ a k I, Lock σ l a k ∧ Phase σ l a t k I ∧ Covers σ t I

variable {I : Finset A}

theorem Phase.live (h : Phase σ l a t k I) : t ∈ σ.pool.dom := by
  cases h with
  | first _ ht | second _ ht _ _ | both _ _ _ ht _ _ _ _ | last _ ht _ _ _ | finish _ ht =>
    exact FMap.mem_dom_of_eq_some ht

private theorem covers_other (hc : Covers σ t I) (hi : i ∈ I)
    (h : ∀ j, j ≠ i → View σ τ j ∧ (k.2 = some j → k' = k)) : Covers τ t I :=
  fun s hst hs => (h s (fun e => hs (e.symm ▸ hi))).1.1.trans (hc s hst hs)

theorem Phase.child (h : Phase σ l a t k I) (hl : Lock σ l a k) (hc : Covers σ t I)
    (hi : i ∈ I) (hs : Step M sem σ g i B N τ) : Active τ l t := by
  cases h with
  | first | finish => simp at hi
  | second hn ht hj w =>
    obtain rfl := Finset.mem_singleton.mp hi
    obtain ⟨d, k', eq, hl', w', h⟩ := w.step hl hs
    rw [← eq] at w'
    exact ⟨a, k', _, hl', .second hn ((h t hn.symm).1.1.trans ht) hj w', covers_other hc hi h⟩
  | last hn ht hj w eq =>
    obtain rfl := Finset.mem_singleton.mp hi
    obtain ⟨d, k', eq', hl', w', h⟩ := w.step hl hs
    exact ⟨a, k', _, hl', .last hn ((h t hn.symm).1.1.trans ht) hj w' (by omega), covers_other hc hi h⟩
  | @both s j p u v hn hm hne ht hj w w' eq =>
    rcases Finset.mem_insert.mp hi with ei | ei
    · subst i
      obtain ⟨d, k', eq', hl', w₁, h⟩ := w.step hl hs
      have w₂ := w'.transport (h j hne.symm).1 (h j hne.symm).2
      exact ⟨a, k', _, hl', .both hn hm hne ((h t hn.symm).1.1.trans ht) hj w₁ w₂ (by omega),
        covers_other hc hi h⟩
    · have ej := Finset.mem_singleton.mp ei
      subst i
      obtain ⟨d, k', eq', hl', w₂, h⟩ := w'.step hl hs
      have w₁ := w.transport (h s hne).1 (h s hne).2
      exact ⟨a, k', _, hl', .both hn hm hne ((h t hm.symm).1.1.trans ht) hj w₁ w₂ (by omega),
        covers_other hc hi h⟩

theorem start_step (hs : Step M sem σ g t B N τ)
    (ht : σ.pool.val t = some (wide l, part l (.num 0))) (hc : Covers σ t ∅) : Active τ l t := by
  obtain ⟨a, r, p, T, _, _, h, rfl⟩ := hs.newlock_inv ht
  cases h with
  | newlock _ _ _ hp _ hm hj hj' =>
    have eq := hp _ _ _ hm (show part l (.num 0) ∈ sem (occupied l) from ⟨_, rfl⟩)
      ⟨_, join_comm hj⟩ ⟨_, join_comm (join_emp _)⟩
    subst r
    have eq := join_cancel (join_comm hj) (join_comm (join_emp _))
    rw [eq] at hj'
    have he := join_func hj' (join_comm (join_emp _))
    subst p
    exact ⟨a, (0, none), ∅, FMap.val_insert_self .., .first rfl (FMap.val_insert_self ..),
      fun i hn hi => (FMap.val_insert_of_ne _ hn _).trans (hc i hn hi)⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
