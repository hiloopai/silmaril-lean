module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Cell
import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs

open _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.RAV
open _root_.SSA (FMap Val)
open LifetimeOwnership (Cell)
open Silmaril.X86.MemoryModel.Tso (Byte)
open SchedulerRA (value)

variable {s z : Data} {t j : Nat} {c : Cell} {b d : Byte} {g : History}

private theorem data_ext (hv : s.views = z.views) (hm : s.mem = z.mem) : s = z := by
  cases s; cases z; cases hv; cases hm; rfl

theorem alloc_iff (h : Fresh s c.addr) :
    Reply s (.alloc t c b) z ↔ ∃ k : Time, z = s.stamp t c.addr b k := by
  constructor
  · rintro ⟨_, U, ⟨_, act, hit, sub, _⟩, eq⟩
    obtain ⟨_, _, _, _, k, hk, rfl, mem⟩ := alloc_mem act hit sub
    exact ⟨⟨k, hk⟩, data_ext eq mem⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hv : c.addr ∉ supp (𝔸 := Nat) (s.view t) := fun hx => h.1 (Views.supp_view_subset _ _ hx)
    refine ⟨h.1, _, ⟨_, step_alloc .., ⟨c.addr, k, hk, h.2, ?_, hv, rfl⟩,
      ?_, Finset.disjoint_singleton_left.mpr h.2⟩, rfl⟩
    · dsimp only [value]; rw [Val.supp_num]; simp
    · change {c.addr} ⊆ supp (𝔸 := Nat) ((c.addr, (s.view t).set c.addr k), (s.stamp t c.addr b ⟨k, hk⟩).mem)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left

theorem fresh_of_alloc (h : Reply s (.alloc t c b) z) : Fresh s c.addr := by
  obtain ⟨hv, _, ⟨_, _, _, _, disj⟩, _⟩ := h
  exact ⟨hv, Finset.disjoint_singleton_left.mp disj⟩

theorem after_alloc (h : Fresh s c.addr) (act : Reply s (.alloc t c b) z) :
    Holds s.mem z t c.addr b := by
  obtain ⟨k, rfl⟩ := (alloc_iff h).1 act
  refine ⟨fun hx => h.2 (FMap.dom_subset_supp _ hx), k, s.view t, rfl, ?_⟩
  dsimp only [Data.stamp, Data.view]; rw [Views.view_setView_self]

theorem current {a : Nat} (h : Holds g s t a b) :
    ∃ p, Join p g s.mem ∧ Cur (s.view t) p ∧ (erase p).val a = some (value b) := by
  obtain ⟨fresh, k, V, eq, seen⟩ := h
  let p := wr emp a k k.property (value b) V
  have hp : Cur (V.set a k) p := by
    intro l h e
    by_cases hl : l = a
    · subst l
      rw [show p.val a = _ from wr_val_self ..] at e
      cases Option.some.inj e
      rw [Hist.lastVw_one, Hist.lastTs_one]
      simp
    · rw [show p.val l = _ from wr_val_of_ne _ hl ..] at e
      cases e
  refine ⟨p, eq.symm ▸ join_wr (join_comm (join_emp g)) fresh k k.property _ _, hp.mono seen, ?_⟩
  rw [show erase p = _ from erase_wr ..]
  exact ite_eq_left rfl

theorem write_iff (h : Holds g s t c.addr b) :
    Reply s (.write t c d) z ↔
      ∃ k : Time, (s.view t).ts c.addr < k.val ∧ z = s.stamp t c.addr d k := by
  obtain ⟨_, k, V, eq, seen⟩ := h
  have e := eq ▸ wr_val_self g c.addr k k.property (value b) V
  have bound : k.val ≤ (s.view t).ts c.addr := by simpa using seen c.addr
  constructor
  · rintro ⟨_, ⟨_, act, hit, sub, _⟩, upd⟩
    obtain ⟨_, _, l, hl, gt, _, rfl, mem⟩ := write_mem e act hit sub
    exact ⟨⟨l, hl⟩, gt, data_ext upd mem⟩
  · rintro ⟨l, gt, rfl⟩
    refine ⟨_, ⟨_, step_write e ?_, ⟨l.val, l.property, gt, ?_, rfl⟩,
      Finset.empty_subset _, Finset.disjoint_empty_left _⟩, rfl⟩
    · rw [Hist.firstTs_one]; exact bound
    · rw [Hist.lastTs_one]; exact bound.trans_lt gt

theorem after_write (h : Holds g s t c.addr b) (act : Reply s (.write t c d) z) :
    Holds g z t c.addr d := by
  obtain ⟨l, _, rfl⟩ := (write_iff h).1 act
  obtain ⟨fresh, k, V, mem, _⟩ := h
  refine ⟨fresh, l, s.view t, ?_, ?_⟩
  · unfold Data.stamp; rw [mem, wr_wr]
  · dsimp only [Data.stamp, Data.view]; rw [Views.view_setView_self]

theorem read_iff (h : Holds g s t c.addr b) :
    Reply s (.read t c d) z ↔
      d = b ∧ z = ⟨s.views.setView (slot t) (s.view t), s.mem⟩ := by
  obtain ⟨_, k, V, eq, seen⟩ := h
  have e := eq ▸ wr_val_self g c.addr k k.property (value b) V
  constructor
  · rintro ⟨_, ⟨_, act, hit, sub, _⟩, upd⟩
    obtain ⟨_, _, val, rfl, mem⟩ := read_mem e act hit sub
    rw [Hist.lastVal_one] at val
    rw [Hist.lastVw_one, SSA.RA.View.sup_eq_left seen] at upd
    exact ⟨BitVec.eq_of_toNat_eq (Val.num.inj val), data_ext upd mem⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, ⟨_, step_read e ?_, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩, rfl⟩
    · rw [Hist.lastTs_one]; simpa using seen c.addr
    · rw [Hist.lastVw_one, Hist.lastVal_one]
      rw [SSA.RA.View.sup_eq_left seen]
      rfl

theorem free_iff (h : Holds g s t c.addr b) :
    Reply s (.free t c) z ↔ z = ⟨s.views.setView (slot t) (s.view t), g⟩ := by
  obtain ⟨fresh, k, V, eq, seen⟩ := h
  have e := eq ▸ wr_val_self g c.addr k k.property (value b) V
  have out : FMap.erase s.mem c.addr = g := by rw [eq, remove_wr, remove_of_not_mem fresh]
  constructor
  · rintro ⟨_, ⟨_, act, hit, sub, _⟩, upd⟩
    obtain ⟨_, _, rfl, mem⟩ := free_mem e act hit sub
    exact data_ext upd (mem.trans out)
  · rintro rfl
    refine ⟨_, ⟨_, step_free e ?_, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩, rfl⟩
    · rw [Hist.firstTs_one]; simpa using seen c.addr
    · rw [out]; rfl

theorem view_spawn (s : Data) (t j : Nat) (nz : j ≠ 0) :
    (s.spawn t j).view j = s.view t := by
  simp only [Data.spawn, Data.view, slot, ite_eq_right nz, Views.view_setView_self]

theorem view_join (s : Data) (t j : Nat) (nz : j ≠ 0) (other : t ≠ j) :
    (s.join t j).view t = s.view t ⊔ s.view j := by
  have ne : slot t ≠ .inl j := by simp [slot, SSA.Thr.main]; split <;> simp_all
  simp only [Data.view, Data.join, Views.view_dropThr_of_ne _ ne, Views.view_setView_self]
  rw [show Sum.inl j = slot j from (ite_eq_right nz).symm]

theorem holds_spawn {a : Nat} (h : Holds g s t a b) (nz : j ≠ 0) :
    Holds g (s.spawn t j) j a b := by
  obtain ⟨fresh, k, V, eq, seen⟩ := h
  exact ⟨fresh, k, V, eq, by rwa [view_spawn _ _ _ nz]⟩

theorem holds_join {a : Nat} (h : Holds g s j a b) (nz : j ≠ 0) (other : t ≠ j) :
    Holds g (s.join t j) t a b := by
  obtain ⟨fresh, k, V, eq, seen⟩ := h
  refine ⟨fresh, k, V, eq, ?_⟩
  rw [view_join _ _ _ nz other]
  exact seen.trans (SSA.RA.View.le_sup_right _ _)

theorem stale_after_write (h : Holds g s t c.addr b) (nz : j ≠ 0) (other : t ≠ j)
    (act : Reply (s.spawn t j) (.write j c d) z) :
    (mach Nat).step ⟨.read, (c.addr, z.view t)⟩ z.mem = none := by
  obtain ⟨k, gt, rfl⟩ := (write_iff (holds_spawn h nz)).1 act
  rw [view_spawn s t j nz] at gt
  have ne : slot t ≠ .inl j := by simp [slot, SSA.Thr.main]; split <;> simp_all
  have eq : ((s.spawn t j).stamp j c.addr d k).view t = s.view t := by
    dsimp only [Data.stamp, Data.spawn, Data.view]
    rw [show slot j = .inl j from ite_eq_right nz, Views.view_setView_of_ne _ ne,
      Views.view_setView_of_ne _ ne]
  apply step_read_race (wr_val_self s.mem c.addr k k.property (value d) ((s.spawn t j).view j))
  rw [eq, Hist.lastTs_one]
  exact gt

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
