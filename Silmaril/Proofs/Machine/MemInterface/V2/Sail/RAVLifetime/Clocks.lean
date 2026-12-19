module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Word
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Laws
import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs

open _root_.SSA.Nom _root_.SSA.RAV
open _root_.SSA (FMap Val Thr)
open Silmaril.X86.MemoryModel.Tso (Byte Execution)
open SchedulerRA (value)
open LifetimeOwnership

variable {V U : View} {g : History} {c : Cell} {a b i j n : Nat} {z : Data}

private def pair (V : View) (i : Nat) (U : View) (g : History) : Data :=
  ⟨(Views.init V).setView (.inl i) U, g⟩

private theorem child_view (nz : i ≠ 0) : (pair V i U g).view i = U := by
  change ((Views.init V).setView (.inl i) U).view (slot i) = _
  rw [show slot i = .inl i from ite_eq_right nz, Views.view_setView_self]

private theorem change_child (nz : i ≠ 0) (W : View) :
    (pair V i U g).views.setView (slot i) W = (pair V i W g).views := by
  rw [show slot i = .inl i from ite_eq_right nz]
  dsimp only [pair, Views.setView, Views.thr_mk, Views.main_mk, Views.lk_mk]
  rw [FMap.insert_insert]

private theorem stamp_child (nz : i ≠ 0) (d : Byte) (k : Time) :
    (pair V i U g).stamp i a d k =
      pair V i (U.set a k) (wr g a k k.property (value d) U) := by
  unfold Data.stamp
  rw [child_view nz, change_child nz]
  rfl

private theorem join_child (h : V ≤ U) : (pair V i U g).join 0 i = initial U g := by
  have max : V ⊔ U = U := SSA.RA.View.ext_ts (funext fun a => max_eq_right (h a))
  have e : (FMap.empty : FMap Nat View).erase i = FMap.empty := by
    apply FMap.ext_val
    funext a
    by_cases ha : a = i <;> simp [ha]
  unfold Data.join
  rw [show (pair V i U g).views.view (.inl i) = U from Views.view_setView_self (Views.init V) (Sum.inl i) U]
  change Data.mk (Views.mk (V ⊔ U) ((FMap.empty.insert i U).erase i) FMap.empty) g = _
  rw [SSA.Pool.fmap_erase_insert_self, e, max]
  rfl

theorem fresh_initial : Fresh (initial V g) a ↔ a ∉ supp V ∧ a ∉ supp g := by
  dsimp only [Fresh, initial, Views.init]
  simp [Views.supp_mk, FMap.supp_empty]

private theorem fresh_pair (ha : Fresh (initial V g) a) (hne : a ≠ i) : Fresh (pair V i V g) a := by
  obtain ⟨hv, hg⟩ := fresh_initial.1 ha
  refine ⟨?_, hg⟩
  have e := FMap.supp_insert_subset FMap.empty i V
  change a ∉ supp (Views.mk V (FMap.empty.insert i V) FMap.empty)
  rw [Views.supp_mk, FMap.supp_empty]
  simp only [Finset.union_empty, Finset.mem_union, not_or]
  refine ⟨hv, fun hx => ?_⟩
  simpa [FMap.supp_empty, hne, hv] using e hx

private theorem fresh_set (ha : Fresh (initial V g) a) (hne : a ≠ b) (k : Time) :
    Fresh (initial (V.set b k) g) a := by
  obtain ⟨hv, hg⟩ := fresh_initial.1 ha
  refine fresh_initial.2 ⟨fun hx => ?_, hg⟩
  simpa [hne, hv] using SSA.RA.View.supp_set_subset V b k hx

private theorem fresh_store (ha : Fresh (initial V g) a) (hne : a ≠ b) (k : Time) :
    Fresh ((initial V g).stamp 0 b 0 k) a := by
  obtain ⟨hv, hg⟩ := fresh_initial.1 ha
  refine ⟨(fresh_set ha hne k).1, fun hx => ?_⟩
  have hh := supp_wr_subset g b k k.property (value 0) V hx
  dsimp only [value] at hh
  simp [Val.supp_num, hne, hg, hv] at hh

private theorem cons {es : List Event} {s : Data} {e : Event} :
    Execution Reply s (e :: es) z ↔ ∃ q, Reply s e q ∧ Execution Reply q es z :=
  ⟨fun h => by cases h; exact ⟨_, by assumption, by assumption⟩, fun ⟨_, h, k⟩ => .cons h k⟩

private theorem nil {s : Data} : Execution Reply s [] z ↔ z = s :=
  ⟨fun h => by cases h; rfl, fun h => by subst z; exact .nil s⟩

private theorem first_iff (hi : Fresh (initial V g) i) (ha : Fresh (initial V g) c.addr)
    (nz : i ≠ 0) (ne : c.addr ≠ i) :
    Execution Reply (initial V g) (Workers.first c i) z ↔
      ∃ k : Time, z = initial (V.set c.addr k) g := by
  let s := pair V i V g
  have fresh := fresh_pair ha ne
  have spawn : Reply (initial V g) (.sync 0 (.spawn i)) s := ⟨hi.1, hi.2, rfl⟩
  have join (k : Time) : (pair V i (V.set c.addr k) g).join 0 i = initial (V.set c.addr k) g :=
    join_child (SSA.RA.View.le_set (by rw [SSA.RA.View.ts_eq_zero (fresh_initial.1 ha).1]; exact Nat.zero_le _))
  have free (k : Time) (u : Data) :
      Reply (s.stamp i c.addr 2 k) (.free i c) u ↔ u = pair V i (V.set c.addr k) g := by
    have held := after_alloc (t := i) (b := 2) fresh ((alloc_iff fresh).2 ⟨k, rfl⟩)
    rw [free_iff held, stamp_child nz, child_view nz, change_child nz]
    rfl
  dsimp only [Workers.first]
  simp only [cons, nil]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, _, make, _, del, _, rfl, _, rfl, rfl⟩
    obtain ⟨k, rfl⟩ := (alloc_iff fresh).1 make
    obtain rfl := (free k _).1 del
    exact ⟨k, join k⟩
  · rintro ⟨k, rfl⟩
    exact ⟨s, spawn, _, (alloc_iff fresh).2 ⟨k, rfl⟩, _, (free k _).2 rfl, _, rfl, _, (join k).symm, rfl⟩

private theorem second_iff (hb : Fresh (initial V g) c.addr) (hj : Fresh (initial V g) j)
    (nz : j ≠ 0) (ne : j ≠ c.addr) (d : Byte) :
    Execution Reply (initial V g) (transfer c j d) z ↔
      d = 1 ∧ ∃ k l : Time, k.val < l.val ∧ z = initial (V.set c.addr l) g := by
  let p := initial V g
  let m (k : Time) := p.stamp 0 c.addr 0 k
  let u (k : Time) := (m k).spawn 0 j
  let w (k l : Time) := (u k).stamp j c.addr 1 l
  let y (k l : Time) := (w k l).join 0 j
  have spawn (k : Time) : Reply (m k) (.sync 0 (.spawn j)) (u k) :=
    ⟨(fresh_store hj ne k).1, (fresh_store hj ne k).2, rfl⟩
  have held (k : Time) : Holds g (u k) j c.addr 0 :=
    holds_spawn (after_alloc hb ((alloc_iff hb).2 ⟨k, rfl⟩)) nz
  have twin (k : Time) : u k = pair (V.set c.addr k) j (V.set c.addr k) (m k).mem := rfl
  have write (k : Time) (q : Data) :
      Reply (u k) (.write j c 1) q ↔ ∃ l : Time, k.val < l.val ∧ q = w k l := by
    rw [write_iff (held k), show ((u k).view j).ts c.addr = k.val by rw [twin, child_view nz]; simp]
  have back (k l : Time) (gt : k.val < l.val) : Holds g (y k l) 0 c.addr 1 :=
    holds_join (after_write (held k) ((write k _).2 ⟨l, gt, rfl⟩)) nz nz.symm
  have solo (k l : Time) (gt : k.val < l.val) : y k l = initial (V.set c.addr l) (w k l).mem := by
    have le : V.set c.addr k ≤ (V.set c.addr k).set c.addr l := SSA.RA.View.le_set (by simpa using gt.le)
    unfold y w
    rw [twin, stamp_child nz, join_child le, set_set]
    rfl
  have read (k l : Time) (gt : k.val < l.val) (q : Data) :
      Reply (y k l) (.read 0 c d) q ↔ d = 1 ∧ q = y k l := by
    rw [read_iff (back k l gt), solo k l gt]
    rfl
  have free (k l : Time) (gt : k.val < l.val) (q : Data) :
      Reply (y k l) (.free 0 c) q ↔ q = initial (V.set c.addr l) g := by
    rw [free_iff (back k l gt), solo k l gt]
    rfl
  simp only [transfer, cons, nil]
  constructor
  · rintro ⟨_, born, _, ⟨_, _, rfl⟩, _, store, _, rfl, _, rfl, _, rd, _, del, _, rfl, rfl⟩
    obtain ⟨k, rfl⟩ := (alloc_iff hb).1 born
    obtain ⟨l, gt, rfl⟩ := (write k _).1 store
    obtain ⟨v, rfl⟩ := (read k l gt _).1 rd
    exact ⟨v, k, l, gt, (free k l gt _).1 del⟩
  · rintro ⟨v, k, l, gt, rfl⟩
    exact ⟨m k, (alloc_iff hb).2 ⟨k, rfl⟩, u k, spawn k, w k l, (write k _).2 ⟨l, gt, rfl⟩,
      _, rfl, y k l, rfl, _, (read k l gt _).2 ⟨v, rfl⟩, _, (free k l gt _).2 rfl, _, rfl, rfl⟩

theorem split_word {T : Type} {step : T → Event → T → Prop}
    {s z : T} {xs ys : List Event} (go : Execution step s (xs ++ ys) z) :
    ∃ q, Execution step s xs q ∧ Execution step q ys z := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil _, go⟩
  | cons _ _ ih =>
    cases go with
    | cons head tail =>
      obtain ⟨q, pre, post⟩ := ih tail
      exact ⟨q, .cons head pre, post⟩

theorem replies_iff (names : Names (initial V g) a b i j) (d : Byte) :
    Execution Reply (initial V g) (word a b n i j d) z ↔
      d = 1 ∧ ∃ x k l : Time, k.val < l.val ∧ z = initial ((V.set a x).set b l) g := by
  have hd := names.distinct
  have hz := names.root
  simp at hd hz
  have f (q : Data) := first_iff (c := ⟨a, n⟩) (z := q)
    (names.outside i (by simp)) (names.outside a (by simp)) (by grind) (by grind)
  have t (x : Time) := second_iff (c := ⟨b, n + 1⟩) (z := z)
    (fresh_set (b := a) (names.outside b (by simp)) (by grind) x)
    (fresh_set (b := a) (names.outside j (by simp)) (by grind) x) (by grind) (by grind) d
  constructor
  · intro h
    obtain ⟨q, pre, post⟩ := split_word (xs := Workers.first _ i) h
    obtain ⟨x, rfl⟩ := (f q).1 pre
    obtain ⟨v, k, l, gt, eq⟩ := (t x).1 post
    exact ⟨v, x, k, l, gt, eq⟩
  · rintro ⟨v, x, k, l, gt, eq⟩
    exact ((f _).2 ⟨x, rfl⟩).append ((t x).2 ⟨v, k, l, gt, eq⟩)

/-- Just before joining the second child, a direct probe at the parent's view
faults for every choice of timestamps. The program itself is waiting to join. -/
theorem waiting_read {s before : Data} {c : Cell} {j : Nat} (nz : j ≠ 0)
    (pre : Execution Reply s ((transfer c j 1).take 4) before) :
    (SSA.RAV.mach Nat).step ⟨.read, (c.addr, before.view 0)⟩ before.mem = none := by
  change Execution Reply s [.alloc 0 c 0, .sync 0 (.spawn j), .write j c 1, .sync j .finish] before at pre
  simp only [cons, nil] at pre
  obtain ⟨_, alloc, _, ⟨_, _, rfl⟩, _, write, _, rfl, rfl⟩ := pre
  exact stale_after_write (after_alloc (fresh_of_alloc alloc) alloc) nz nz.symm write

theorem give_back {s before after : Data} {c : Cell} {j : Nat} (nz : j ≠ 0)
    (pre : Execution Reply s ((transfer c j 1).take 4) before)
    (join : Reply before (.sync 0 (.join j)) after) :
    ∃ p, SSA.SepAlg.Join p s.mem before.mem ∧ after.mem = before.mem ∧
      (SSA.RAV.erase p).val c.addr = some (value 1) ∧
      SSA.RAV.Cur (before.view j) p ∧ SSA.RAV.Cur (after.view 0) p := by
  change Execution Reply s [.alloc 0 c 0, .sync 0 (.spawn j), .write j c 1, .sync j .finish] before at pre
  simp only [cons, nil] at pre
  obtain ⟨_, alloc, _, ⟨_, _, rfl⟩, _, write, _, rfl, rfl⟩ := pre
  subst after
  have h := after_alloc (fresh_of_alloc alloc) alloc
  obtain ⟨p, split, seen, payload⟩ := current (after_write (holds_spawn h nz) write)
  refine ⟨p, split, rfl, payload, seen, ?_⟩
  rw [view_join _ _ _ nz nz.symm]
  exact seen.mono (SSA.RA.View.le_sup_right _ _)

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
