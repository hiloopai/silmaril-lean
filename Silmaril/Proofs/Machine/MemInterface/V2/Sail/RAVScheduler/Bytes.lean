module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Turns

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

/-- Forgetting the label yields one actual scheduler step without a fresh binder. -/
theorem turn_step (h : Turn root c z d) :
    SSA.RAV.RPoolStep (SSA.RAV.mach Nat) c.control c.mem ∅ d.control d.mem := by
  cases h with
  | read node st | write node st =>
    obtain ⟨O, eq, mem⟩ := st
    exact .base node ⟨O, eq, mem, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  | acquire node free => exact .acquire node free
  | release node held => exact .release node held

theorem store_agrees {w : SSA.Heap Nat} (h : agrees u w) (a : Nat) (b : Byte) :
    agrees (writeMem u a [b]) (w.set a (value b)) := by
  intro x
  by_cases hx : x = a
  · subst x; simp [SSA.Heap.set_val, writeMem, entryByte]
  · have miss : entryByte a [b] x = none :=
      (RA.entry_none ..).mpr (by unfold RA.InSpan; simp; omega)
    simp [SSA.Heap.set_val, writeMem, miss, hx, h x]

private theorem byte_inj {a b : Byte} (h : value a = value b) : a = b := by
  exact BitVec.eq_of_toNat_eq (SSA.Val.num.inj h)

private theorem bytes_unique {w : SSA.Heap Nat} (g : agrees u w) (h : agrees v w) : u = v := by
  funext a
  have eq := (g a).symm.trans (h a)
  cases e : u a <;> cases f : v a <;> simp [e, f] at eq ⊢
  exact byte_inj eq

variable {m : SSA.RAV.Mem Nat} {V : SSA.RA.View Nat} {a : Nat} {b : Byte}

/-- A current read leaves both the view and history unchanged. -/
theorem read_now (cur : SSA.RAV.Cur V m) (eq : (SSA.RAV.erase m).val a = some (value b)) :
    SSA.RAF.CompactStep m V (.read a (value b)) m V := by
  obtain ⟨h, hm, hv⟩ := SSA.RAV.exists_hist_of_erase eq
  obtain ⟨vw, ts⟩ := cur a h hm
  refine ⟨_, SSA.RAV.step_read hm ts, ?_⟩
  rw [SSA.RA.View.sup_eq_left vw, hv]
  exact Set.mem_singleton _

/-- Any time strictly above the current view is legal. -/
theorem write_later (cur : SSA.RAV.Cur V m) (mapped : a ∈ m.dom)
    (t : Nat) (ht : 0 < t) (later : V.ts a < t) :
    SSA.RAF.CompactStep m V (.write a (value b)) (SSA.RAV.wr m a t ht (value b) V) (V.set a t) := by
  obtain ⟨h, hm⟩ := SSA.RAV.exists_hist mapped
  have ts := (cur a h hm).2
  exact ⟨_, SSA.RAV.step_write hm (h.firstTs_le_lastTs.trans ts),
    t, ht, later, lt_of_le_of_lt ts later, rfl⟩

/-- Every successful labelled RAV turn projects to SC, even without currency. -/
theorem erase_turn (h : Turn root c z d) (before : agrees u (SSA.RAV.erase c.mem))
    (after : agrees v (SSA.RAV.erase d.mem)) :
    lift Protocol.step u z v := by
  cases h with
  | acquire | release => exact bytes_unique after before
  | @read i a b f m V node st =>
    obtain ⟨O, act, mem⟩ := st
    cases hm : c.mem.val a with
    | none => rw [SSA.RAV.step_read_none hm] at act; cases act
    | some h =>
      obtain ⟨_, _, hv, _, rfl⟩ := SSA.RAV.read_mem hm act mem (Finset.empty_subset _)
      have same := bytes_unique after before
      subst v
      have byte := (before a).symm.trans (SSA.RAV.erase_val_some hm)
      rw [← hv] at byte
      obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp byte
      rw [byte_inj he] at hx
      exact .load _ _ _ _ (by simp [readMem, hx])
  | @write i a b f m V node st =>
    obtain ⟨O, act, mem⟩ := st
    cases hm : c.mem.val a with
    | none => rw [SSA.RAV.step_write_none hm] at act; cases act
    | some h =>
      obtain ⟨_, _, t, ht, _, _, _, rfl⟩ := SSA.RAV.write_mem hm act mem (Finset.empty_subset _)
      dsimp only at after
      rw [SSA.RAV.erase_wr] at after
      rw [bytes_unique after (store_agrees before a b)]
      exact .store ..

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
