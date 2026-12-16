module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Shares

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Machine NaturalOrder.Proofs
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {a : A} {R : Std.Fml A}

private theorem first_child {p : Resources A}
    (hs : (M).SafeDRev sem P Sp D (parallel l a R) p) :
    ∃ K, (M).SafeDRev sem (fun _ => ∅) (fun _ => sem (half a R)) K (increment l a) (share a R) := by
  obtain ⟨_, pc, _, hm, _, cont⟩ := hs.unfold.fork (half a R) (half a R) _ rfl
  change pc = share a R at hm
  subst pc
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset D
  exact ⟨_, (cont t ht).1⟩

/-- Follow the parent's abstract joins, returning the two singleton half shares. -/
private theorem reunited (hs : (M).SafeDRev sem P Sp D (parallel l a R) (full a R)) :
    ∃ K, (M).SafeDRev sem P Sp K (finish l a) (full a R) := by
  obtain ⟨_, pc, pp, hm, hj, cont⟩ := hs.unfold.fork (half a R) (half a R) _ rfl
  change pc = share a R at hm
  subst pc
  have eq := join_cancel (join_comm hj) (halves a R)
  subst pp
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset D
  have h₁ := join_hdl_of_not_mem (z := share a R) (a := t) (half a R) (by simp [share, cell])
  have par := (cont t ht).2 _ h₁
  obtain ⟨_, pc, pp, hm, hj, cont⟩ := par.unfold.fork (half a R) (half a R) _ rfl
  change pc = share a R at hm
  subst pc
  have eq := join_cancel (join_comm hj) (join_comm h₁)
  subst pp
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (insert t D)
  have hne : u ≠ t := fun e => hu (e ▸ Finset.mem_insert_self ..)
  have h₂ := join_hdl_of_not_mem (z := hdl (Heap A) t (half a R)) (a := u) (half a R)
    (by simpa [hdl] using hne)
  have h₃ := join_hdl_of_not_mem (z := share a R) (a := u) (half a R) (by simp [share, cell])
  have j1 := after_join ((cont u hu).2 _ h₂) (join_comm h₂) rfl (join_comm h₃)
  exact ⟨_, after_join j1 h₃ rfl (halves a R)⟩

theorem necessary (hs : (M).SafeDRev sem P Sp D (program l R) (part l (.num 0))) :
    (∀ n : ℕ, part l (.num n) ∈ sem R) ∧
    (∀ v, part l v ∈ sem R → ∃ K, (v, part l v) ∈ P K) := by
  obtain ⟨_, pc, pp, hm, hj, cont⟩ := hs.unfold.newlock R _ rfl
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  rcases sub_cell hj with he | he
  · subst pc
    have eq := (join_func (join_comm (join_emp pp)) hj)
    subst pp
    obtain ⟨_, hc⟩ := first_child (cont a ha _ (combine (Heap.single l (.num 0)) (full a R).2))
    exact (child_nonempty hc hm).elim
  · subst pc
    have eq := join_cancel (join_comm hj) (join_comm (join_emp _))
    subst pp
    have par := cont a ha _ (join_comm (join_emp (full a R)))
    obtain ⟨_, hc⟩ := first_child par
    constructor
    · intro n
      induction n with
      | zero => exact hm
      | succ n ih => exact closed hc ih
    · obtain ⟨_, hf⟩ := reunited par
      obtain ⟨F, p, hp, rest⟩ := hf.unfold.destroy a _ rfl
      have eqF : F = R := (cell_sub_full ⟨_, hp⟩ (FMap.val_single_self ..)).1
      subst F
      have eqp := join_cancel hp (join_comm (join_emp _))
      subst p
      intro v hv
      obtain ⟨K, hr⟩ := after_read (rest _ hv _ (join_comm (join_emp _)))
      exact ⟨K, hr.unfold.ret v rfl⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
