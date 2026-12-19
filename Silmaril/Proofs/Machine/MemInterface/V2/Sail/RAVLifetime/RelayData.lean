module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayDefs
import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms

/-! Neel Krishnaswami wrote SSA-v2, CSL, the RAV machine and the verified
handoff prog1. This extension of Silmaril's RAVLifetime bridge
studies the data replies of serial workers sharing one live byte. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
open RAVLifetime LifetimeOwnership
open Silmaril.X86.MemoryModel.Tso (Byte Execution)
open _root_.SSA (FMap Val)
open _root_.SSA.Nom _root_.SSA.RAV
open SchedulerRA (value)

variable {V : View} {g m : History} {c : Cell} {b d v : Byte} {i : Nat} {s z : Data}

private theorem stamp_fresh (hi : Fresh (initial V m) i) (ne : i ≠ c.addr) (k : Time) :
    Fresh ((initial V m).stamp 0 c.addr b k) i := by
  obtain ⟨hv, hm⟩ := fresh_initial.1 hi
  change Fresh (initial (V.set c.addr k) (wr m c.addr k k.property (value b) V)) i
  refine fresh_initial.2 ⟨fun hx => ?_, fun hx => ?_⟩
  · simpa [ne, hv] using SSA.RA.View.supp_set_subset V c.addr k hx
  · have e := supp_wr_subset m c.addr k k.property (value b) V hx
    dsimp only [value] at e
    simp [Val.supp_num, ne, hm, hv] at e

/-- The worker disappears at join. Its store then has exactly the data
endpoint of the same store by main, including the published view. -/
theorem joined_stamp (nz : i ≠ 0) (k : Time) (inc : V.ts c.addr < k.val) :
    (((initial V m).spawn 0 i).stamp i c.addr b k).join 0 i =
      (initial V m).stamp 0 c.addr b k := by
  let U := V.set c.addr k
  have eq : V ⊔ U = U := SSA.RA.View.ext_ts
    (funext fun a => max_eq_right (SSA.RA.View.le_set inc.le a))
  have empty : (FMap.empty : FMap Nat View).erase i = FMap.empty := by
    apply FMap.ext_val
    funext a
    by_cases ha : a = i <;> simp [ha]
  unfold Data.join Data.stamp
  rw [view_spawn _ _ _ nz, show slot i = .inl i from ite_eq_right nz]
  rw [Views.view_setView_self]
  change Data.mk (Views.mk (V ⊔ U) (((FMap.empty.insert i V).insert i U).erase i) FMap.empty)
    (wr m c.addr k k.property (value b) V) = _
  rw [FMap.insert_insert, SSA.Pool.fmap_erase_insert_self, empty, eq]
  rfl

private theorem cons {es : List Event} {e : Event} :
    Execution RAVLifetime.Reply s (e :: es) z ↔
      ∃ u, RAVLifetime.Reply s e u ∧ Execution RAVLifetime.Reply u es z :=
  ⟨fun h => by cases h; exact ⟨_, by assumption, by assumption⟩, fun ⟨_, h, t⟩ => .cons h t⟩

/-- Continuation form. No premise about feasibility of the tail. -/
theorem round_append (hold : Holds g (initial V m) 0 c.addr b)
    (nz : i ≠ 0) (hi : Fresh (initial V m) i) (es : List Event) :
    Execution RAVLifetime.Reply (initial V m) (round c (i, d) ++ es) z ↔
      ∃ k : Time, V.ts c.addr < k.val ∧
        Execution RAVLifetime.Reply ((initial V m).stamp 0 c.addr d k) es z := by
  have wrt (q : Data) := write_iff (c := c) (d := d) (z := q) (holds_spawn hold nz)
  rw [view_spawn _ _ _ nz] at wrt
  simp only [round, List.cons_append, List.nil_append, cons]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, _, write, _, rfl, _, rfl, rest⟩
    obtain ⟨k, gt, rfl⟩ := (wrt _).1 write
    exact ⟨k, gt, joined_stamp nz k gt ▸ rest⟩
  · rintro ⟨k, gt, rest⟩
    refine ⟨_, ⟨hi.1, hi.2, rfl⟩, _, (wrt _).2 ⟨k, gt, rfl⟩, _, rfl, _, rfl, ?_⟩
    rw [joined_stamp nz k gt]
    exact rest

private theorem stamped_available {ps : List Job} (avail : Available (initial V m) c ps)
    (k : Time) : Available ((initial V m).stamp 0 c.addr b k) c ps := by
  intro p hp
  obtain ⟨nz, ne, f⟩ := avail p hp
  exact ⟨nz, ne, stamp_fresh f ne k⟩

/-- The entry stamp is still open. Each round raises its strict lower bound by one. -/
private theorem suffix_iff (ps : List Job) (lo : Nat)
    (held : ∀ k : Time, lo < k.val → Holds g ((initial V m).stamp 0 c.addr b k) 0 c.addr b)
    (avail : Available (initial V m) c ps) :
    (∃ k : Time, lo < k.val ∧ Execution RAVLifetime.Reply
      ((initial V m).stamp 0 c.addr b k) (suffix c v ps) z) ↔
    v = last b ps ∧ ∃ w : Time, lo + ps.length < w.val ∧ z = initial (V.set c.addr w) g := by
  induction ps generalizing lo V m b with
  | nil =>
    have done (k : Time) (gt : lo < k.val) :
        Execution RAVLifetime.Reply ((initial V m).stamp 0 c.addr b k) (suffix c v []) z ↔
          v = b ∧ z = initial (V.set c.addr k) g := by
      let u := (initial V m).stamp 0 c.addr b k
      have read (x : Data) : RAVLifetime.Reply u (.read 0 c v) x ↔ v = b ∧ x = u :=
        read_iff (held k gt)
      have free (x : Data) : RAVLifetime.Reply u (.free 0 c) x ↔ x = initial (V.set c.addr k) g :=
        free_iff (held k gt)
      simp only [suffix, List.foldr_nil, cons]
      constructor
      · rintro ⟨_, rd, _, del, _, rfl, stop⟩
        cases stop
        obtain ⟨eq, rfl⟩ := (read _).1 rd
        exact ⟨eq, (free _).1 del⟩
      · rintro ⟨eq, rfl⟩
        exact ⟨u, (read _).2 ⟨eq, rfl⟩, _, (free _).2 rfl, _, rfl, .nil _⟩
    constructor
    · rintro ⟨k, gt, go⟩
      obtain ⟨eq, out⟩ := (done k gt).1 go
      exact ⟨eq, k, gt, out⟩
    · rintro ⟨eq, k, gt, out⟩
      exact ⟨k, gt, (done k gt).2 ⟨eq, out⟩⟩
  | cons p ps ih =>
    obtain ⟨i, d⟩ := p
    have more (k : Time) (gt : lo < k.val) :
        Execution RAVLifetime.Reply ((initial V m).stamp 0 c.addr b k)
          (suffix c v ((i, d) :: ps)) z ↔
          v = last d ps ∧ ∃ w : Time, k.val + ps.length < w.val ∧ z = initial (V.set c.addr w) g := by
      let U := V.set c.addr k
      let n := wr m c.addr k k.property (value b) V
      have h : Holds g (initial U n) 0 c.addr b := held k gt
      have fresh : Available (initial U n) c ((i, d) :: ps) := stamped_available avail k
      obtain ⟨nz, _, fi⟩ := fresh (i, d) (by simp)
      have ts : U.ts c.addr = k.val := by simp [U]
      have keep (l : Time) (inc : k.val < l.val) :
          Holds g ((initial U n).stamp 0 c.addr d l) 0 c.addr d :=
        after_write h ((write_iff h).2 ⟨l, ts.symm ▸ inc, rfl⟩)
      change Execution RAVLifetime.Reply (initial U n) (round c (i, d) ++ suffix c v ps) z ↔ _
      rw [round_append h nz fi, ts, ih k.val keep (fun q hq => fresh q (List.mem_cons_of_mem _ hq))]
      simp only [U, set_set]
    constructor
    · rintro ⟨k, gt, go⟩
      obtain ⟨eq, w, ge, out⟩ := (more k gt).1 go
      exact ⟨eq, w, by simp only [List.length_cons]; omega, out⟩
    · rintro ⟨eq, w, ge, out⟩
      let k : Time := ⟨lo + 1, by omega⟩
      have gt : lo < k.val := Nat.lt_succ_self _
      refine ⟨k, gt, (more k gt).2 ⟨eq, w, ?_, out⟩⟩
      simp only [List.length_cons] at ge
      change lo + 1 + ps.length < w.val
      omega

/-- Sharp reply and clock endpoints for every finite list, including no workers. -/
theorem relay_iff (ps : List Job) (ha : Fresh (initial V g) c.addr)
    (avail : Available (initial V g) c ps) :
    Execution RAVLifetime.Reply (initial V g) (relay c b v ps) z ↔
      v = last b ps ∧ ∃ w : Time, ps.length < w.val ∧ z = initial (V.set c.addr w) g := by
  have held (k : Time) (_ : 0 < k.val) :=
    after_alloc (c := c) (b := b) (t := 0) ha ((alloc_iff ha).2 ⟨k, rfl⟩)
  have h := suffix_iff (g := g) (z := z) (v := v) ps 0 held avail
  simp only [Nat.zero_add] at h
  rw [← h, relay, cons]
  constructor
  · rintro ⟨_, alloc, tail⟩
    obtain ⟨k, rfl⟩ := (alloc_iff ha).1 alloc
    exact ⟨k, k.property, tail⟩
  · rintro ⟨k, _, tail⟩
    exact ⟨_, (alloc_iff ha).2 ⟨k, rfl⟩, tail⟩

/-- Prior transfers establish the currency hypothesis for the next one. -/
theorem parent_current {ps : List Job} (nz : ∀ p ∈ ps, p.1 ≠ 0)
    (go : Execution RAVLifetime.Reply (initial V g) (.alloc 0 c b :: ps.flatMap (round c)) z) :
    Holds g z 0 c.addr (last b ps) := by
  have loop (xs : List Job) (s : Data) (d : Byte) (ids : ∀ p ∈ xs, p.1 ≠ 0)
      (h : Holds g s 0 c.addr d) (run : Execution RAVLifetime.Reply s (xs.flatMap (round c)) z) :
      Holds g z 0 c.addr (last d xs) := by
    induction xs generalizing s d with
    | nil => cases run; exact h
    | cons p xs ih =>
      have j := ids p (by simp)
      simp only [List.flatMap_cons, round, List.cons_append, List.nil_append, cons] at run
      obtain ⟨_, ⟨_, _, rfl⟩, _, store, _, rfl, _, rfl, tail⟩ := run
      exact ih _ _ (fun q hq => ids q (List.mem_cons_of_mem _ hq))
        (holds_join (after_write (holds_spawn h j) store) j j.symm) tail
  obtain ⟨_, make, tail⟩ := cons.1 go
  exact loop _ _ _ nz (after_alloc (fresh_of_alloc make) make) tail

/-- The waiting parent would fault on a direct probe, even if the byte
did not change. Join makes the same separated part current for main. -/
theorem hand_back {s u : Data} (h : Holds g s 0 c.addr b) (nz : i ≠ 0)
    (go : Execution RAVLifetime.Reply s ((round c (i, d)).take 3) u)
    (join : RAVLifetime.Reply u (.sync 0 (.join i)) z) :
    (SSA.RAV.mach Nat).step ⟨.read, (c.addr, u.view 0)⟩ u.mem = none ∧ z.mem = u.mem ∧
      ∃ p, SSA.SepAlg.Join p g u.mem ∧ (SSA.RAV.erase p).val c.addr = some (value d) ∧
        SSA.RAV.Cur (u.view i) p ∧ SSA.RAV.Cur (z.view 0) p := by
  change Execution RAVLifetime.Reply s [.sync 0 (.spawn i), .write i c d, .sync i .finish] u at go
  simp only [cons] at go
  obtain ⟨_, ⟨_, _, rfl⟩, _, store, _, rfl, stop⟩ := go
  cases stop
  subst z
  obtain ⟨p, split, seen, bytes⟩ := current (after_write (holds_spawn h nz) store)
  refine ⟨stale_after_write h nz nz.symm store, rfl, p, split, bytes, seen, ?_⟩
  rw [view_join _ _ _ nz nz.symm]
  exact seen.mono (SSA.RA.View.le_sup_right _ _)

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
