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

open SchedulerRA (value)
variable {x : Nat} {v : Nat → Byte} {b : Byte} {h : Heap Nat}

theorem encode_inj : Function.Injective (Option.map value) := by
  intro u v eq
  cases u <;> cases v <;> simp [value] at eq ⊢
  exact BitVec.eq_of_toNat_eq eq

theorem separated (i : Input l j n γ s m) :
    (j.src + n ≤ j.dst ∨ j.dst + n ≤ j.src) ∧ ¬ In j.src n j.peer ∧ ¬ In j.dst n j.peer := by
  obtain ⟨_, ⟨_, pair, peer⟩, _⟩ := i.owned
  have ne := Bytes.nonalias pair
  have apart := Heap.not_mem_right (join_comm peer) (Std.mem_dom_single ..)
  rw [Heap.join_dom pair, Finset.mem_union, Bytes.keys, Bytes.keys, not_or] at apart
  exact ⟨by omega, apart⟩

theorem split_src (sp : Split j n v b h) (hx : In j.src n x) :
    h.val x = some (value (j.before x)) := by
  obtain ⟨_, pair, peer⟩ := sp
  exact Heap.join_val peer (Heap.join_val pair (by rw [Bytes.lookup, ite_eq_left hx]))

theorem split_dst (sp : Split j n v b h) (hx : In j.dst n x) :
    h.val x = some (value (v x)) := by
  obtain ⟨_, pair, peer⟩ := sp
  exact Heap.join_val peer (Heap.join_val (join_comm pair) (by rw [Bytes.lookup, ite_eq_left hx]))

theorem split_peer (sp : Split j n v b h) :
    h.val j.peer = some (value b) := by
  obtain ⟨_, _, peer⟩ := sp
  exact Heap.join_val (join_comm peer) (by simp [Heap.single_val])

theorem split_dom (sp : Split j n v b h) :
    x ∈ h.dom ↔ In j.src n x ∨ In j.dst n x ∨ x = j.peer := by
  obtain ⟨_, pair, peer⟩ := sp
  rw [Heap.join_dom peer, Heap.join_dom pair, Heap.single_dom, Finset.mem_union, Finset.mem_union,
    Bytes.keys, Bytes.keys, Finset.mem_singleton, or_assoc]

theorem input_byte (i : Input l j n γ s m) (hx : In j.src n x ∨ In j.dst n x ∨ x = j.peer) :
    m x = some (j.before x) := by
  obtain ⟨h, sp, _, _, join, _⟩ := i.owned
  apply encode_inj
  rw [← i.bytes x]
  apply Heap.join_val join
  rcases hx with a | a | rfl
  · exact split_src sp a
  · exact split_dst sp a
  · exact split_peer sp

-- Every initially live location has a numeric value in the framed
-- postcondition, even if the main thread returns only a subheap.
theorem final_byte (i : Input l j n γ s m) (sp : Split j n (copied j) j.put h)
    {h' w : Heap Nat} (sub : Sub h h') (fr : Join h' s.frame w)
    (hx : x ∈ s.memory.heap.dom) : w.val x = (updated j n m x).map value := by
  obtain ⟨_, rest⟩ := sub
  unfold updated
  by_cases dst : In j.dst n x
  · have src : In j.src n (j.src + (x - j.dst)) := by unfold In at *; omega
    rw [ite_eq_left dst, input_byte i (.inl src)]
    exact Heap.join_val fr (Heap.join_val (join_comm rest) (split_dst sp dst))
  rw [ite_eq_right dst]
  by_cases peer : x = j.peer
  · subst x
    rw [ite_eq_left rfl]
    exact Heap.join_val fr (Heap.join_val (join_comm rest) (split_peer sp))
  rw [ite_eq_right peer]
  by_cases src : In j.src n x
  · rw [input_byte i (.inl src)]
    exact Heap.join_val fr (Heap.join_val (join_comm rest) (split_src sp src))
  obtain ⟨g, pre, _, _, split, _⟩ := i.owned
  have frame : x ∈ s.frame.dom := by
    rw [Heap.join_dom split, Finset.mem_union, split_dom pre] at hx
    tauto
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp ((s.frame.hdom _).mp frame)
  rw [← i.bytes x, Heap.join_val (join_comm split) hz, Heap.join_val (join_comm fr) hz]

theorem absent (i : Input l j n γ s m) (hx : x ∉ s.memory.heap.dom) :
    updated j n m x = none := by
  obtain ⟨_, sp, _, _, join, _⟩ := i.owned
  have miss := Heap.val_eq_none hx
  rw [i.bytes, Option.map_eq_none_iff] at miss
  rw [Heap.join_dom join, Finset.mem_union, split_dom sp, not_or, not_or, not_or] at hx
  simp [updated, hx.1.2.1, hx.1.2.2, miss]

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
