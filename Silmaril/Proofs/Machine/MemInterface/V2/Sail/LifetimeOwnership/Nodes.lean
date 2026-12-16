module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Bytes
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Parts

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open _root_.SSA Nom Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso RaceUB RangeOwnership
open MixedScheduler (Rights Site Transfer)
open SchedulerRA (value agrees)

variable {X : Type} [Nominal Nat X] {o : Rights} {root : Nat} {q : Site X} {w : Heap Nat}
  {i : Thr Nat} {a : Nat} {c : Cell} {b : Byte} {l : Ledger} {t : Nat} {m n : Mem}

theorem alloc_act (hx : a ∉ supp w) :
    (Std.model Nat).Mt.ActStep (Std.allocA (value b)) w {a} a (w.set a (value b)) := by
  refine ⟨_, (Std.mt_step .alloc _ _).trans (Std.step_alloc ..),
    ⟨a, hx, by simp [value, Val.supp_num], rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hx⟩
  change {a} ⊆ supp (𝔸 := Nat) (a, w.set a (value b))
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

theorem free_act (hx : a ∈ w.dom) :
    (Std.model Nat).Mt.ActStep (Std.freeA a) w ∅ PUnit.unit (w.erase a) :=
  ⟨_, (Std.mt_step .free _ _).trans ((Std.step_free ..).trans (ite_eq_left hx)),
    Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem alloc_agrees (eq : agrees (l.heap m).bytes w) (ok : c.addr ∉ l.retired) :
    agrees ((l.next (.alloc t c b)).heap (writeMem m c.addr [b])).bytes (w.set c.addr (value b)) := by
  intro x
  by_cases hx : x = c.addr <;> simp [Heap.set_val, one, Ledger.heap, Ledger.next, ok, hx, eq x]

theorem free_agrees (eq : agrees (l.heap m).bytes w) :
    agrees ((l.next (.free t c)).heap (writeMem m c.addr [0])).bytes (w.erase c.addr) := by
  intro x
  by_cases hx : x = c.addr <;> simp [Heap.erase_val, one, Ledger.heap, Ledger.next, hx, eq x]

theorem alloc_at {κ : Nat → SchedulerRA.Tree X}
    (inv : At root q (l.heap m).bytes o)
    (node : q.pool.tree i = some (SSA.Tree.node ⟨.inl (.inl Std.SEOp.alloc), value b⟩ κ))
    (ok : c.addr ∉ l.retired) (fresh : c.addr ∉ q.known) (own : o c.addr = .thread (tid root i)) :
    At root ⟨q.pool.setTree i (κ c.addr), q.known ∪ {c.addr}⟩
      ((l.next (.alloc t c b)).heap (writeMem m c.addr [b])).bytes o := by
  obtain ⟨w, g, D, s, eq, inv, acc⟩ := inv
  have hx : c.addr ∉ supp w := fun h => fresh (inv.heap h)
  have names : supp (𝔸 := Nat) (c.addr, w.set c.addr (value b)) ⊆ q.known ∪ {c.addr} := by
    rw [supp_prod, supp_name]
    refine Finset.union_subset Finset.subset_union_right ((Heap.supp_set_subset ..).trans ?_)
    simp only [value, Val.supp_num, Finset.union_empty]
    exact Finset.insert_subset (by simp) (inv.heap.trans Finset.subset_union_left)
  exact grow inv acc node (alloc_act hx) (Finset.disjoint_singleton_left.mpr fresh)
    (by simp) names (by simpa using own) (alloc_agrees eq ok)

theorem free_owns {κ : PUnit → SchedulerRA.Tree X}
    (inv : At root q m o)
    (node : q.pool.tree i = some (SSA.Tree.node ⟨.inl (.inl Std.SEOp.free), a⟩ κ)) :
    a ∈ q.known ∧ o a = .thread (tid root i) ∧ m a ≠ none := by
  obtain ⟨w, g, D, s, eq, inv, acc⟩ := inv
  obtain ⟨live, own⟩ := owns inv acc node a fun u safe =>
    Std.free_ne_none (fun err => safe ((Std.mt_step .free a _).trans err))
  refine ⟨inv.heap (Heap.dom_subset_supp _ live), own, ?_⟩
  intro hn
  have hv := eq a
  rw [hn] at hv
  exact (w.hdom a).mp live hv

theorem free_at {κ : PUnit → SchedulerRA.Tree X}
    (inv : At root q (l.heap m).bytes o)
    (node : q.pool.tree i = some (SSA.Tree.node ⟨.inl (.inl Std.SEOp.free), c.addr⟩ κ)) :
    At root ⟨q.pool.setTree i (κ .unit), q.known⟩
      ((l.next (.free t c)).heap (writeMem m c.addr [0])).bytes o := by
  obtain ⟨w, g, D, s, eq, inv, acc⟩ := inv
  have live := (owns inv acc node c.addr fun u safe =>
    Std.free_ne_none (fun err => safe ((Std.mt_step .free _ _).trans err))).1
  have names : supp (𝔸 := Nat) (PUnit.unit, w.erase c.addr) ⊆ q.known ∪ ∅ := by
    rw [supp_prod, Std.supp_punit, Finset.empty_union, Finset.union_empty]
    exact (Heap.supp_erase_subset ..).trans inv.heap
  have next := grow inv acc node (free_act live) (Finset.disjoint_empty_left _)
    (by simpa using Finset.erase_subset c.addr w.dom) names (by simp) (free_agrees (t := t) (c := c) eq)
  simpa using next

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
