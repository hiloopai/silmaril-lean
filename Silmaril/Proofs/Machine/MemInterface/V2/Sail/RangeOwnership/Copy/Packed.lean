module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start)
open Silmaril.X86.MemoryModel.Tso (Mem)
open Silmaril.SSA.RangeCSL (In)
variable {γ : (model Nat).env Γ} {s : Start Nat} {m : Mem}

open Packed

private theorem location (k x : Nat) (hx : x ≤ k) :
    (model Nat).val (.var (vars k x)) (env k) = x := by
  induction k with
  | zero =>
    have : x = 0 := by omega
    subst x
    simp [vars, ctx, env, Std.val_var_z]
  | succ k ih =>
    unfold vars env
    simp only [ctx]
    by_cases e : x = k + 1
    · subst x; erw [ite_eq_left rfl, Std.val_var_z]
    · erw [ite_eq_right e, Std.val_var_s]
      exact ih (by omega)

private theorem names (k x : Nat) (hx : x ∈ supp (𝔸 := Nat) (env k)) : x ≤ k := by
  induction k with
  | zero =>
    unfold env at hx
    erw [supp_prod, supp_name, Std.supp_punit] at hx
    simpa using hx
  | succ k ih =>
    unfold env at hx
    erw [supp_prod, supp_name, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (ih hx).trans (Nat.le_succ _)
    · rfl

theorem packed (n : Nat) (v : Nat → Byte) (b : Byte) :
    Input (vars (n + n)) (job n v b) n (env (n + n)) (start n v) (bytes n v) := by
  have layout : Layout (vars (n + n)) (job n v b) n (env (n + n)) :=
    ⟨fun x hx => location _ _ (by unfold In job at hx; dsimp at hx; omega),
      fun x hx => location _ _ (by unfold In job at hx; dsimp at hx; omega), location _ _ le_rfl⟩
  let h := Bytes.heap v 0 (n + n + 1)
  refine ⟨layout, ⟨h, ⟨Bytes.heap v 0 (n + n), ?_, ?_⟩,
    ?_, RAModelBridge.initial_wf _, join_emp _, RAModelBridge.initial_visible⟩, ?_⟩
  · simpa [job] using Bytes.adjacent v 0 n n
  · have free : n + n ∉ (Bytes.heap v 0 (n + n)).dom := by rw [Bytes.keys]; unfold In; omega
    simpa [h, job, Bytes.heap] using Heap.join_single free (SchedulerRA.value (v (n + n)))
  · intro x hx
    have le := names _ x hx
    exact Finset.mem_insert_of_mem (Heap.dom_subset_supp h (Bytes.keys.mpr (by unfold In; omega)))
  · intro x
    change h.val x = _
    rw [show h = Bytes.heap v 0 (n + n + 1) from rfl, Bytes.lookup, bytes]
    split <;> rfl

theorem fresh (n : Nat) (v : Nat → Byte) (b : Byte) :
    n + n + 1 ∉ (source (vars (n + n)) (job n v b) n (env (n + n)) (start n v)).known := by
  change n + n + 1 ∉ insert 0 (supp (Bytes.heap v 0 (n + n + 1)))
  rw [Finset.mem_insert, Heap.supp_eq, Finset.mem_union, Bytes.keys]
  rintro (bad | bad | stored)
  · omega
  · unfold In at bad; omega
  · obtain ⟨x, hx⟩ := Heap.mem_rng.mp stored
    rw [Bytes.lookup] at hx
    split at hx <;> simp [SchedulerRA.value] at hx

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
