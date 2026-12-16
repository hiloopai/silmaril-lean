module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Trees
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Bytes

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open _root_.SSA Nom
open Silmaril.X86.MemoryModel.Tso RaceUB Handoff
open MixedScheduler (Ready Site)
open Protocol (World)
variable {q z : Site (Val Nat)} {j a : Nat} {c : Cell} {es : List Event}
  {l k : Ledger} {w v : World Nat} {m : Mem}

@[expose] def changeTable (l : Ledger) (e : Event) (k : Ledger) := l.admits e ∧ k = l.next e

theorem combine (steps : Execution (Issue 0) q es z)
    (world : Execution Ready w (es.map Event.action) v) (tables : Execution changeTable l es k) :
    Execution (Offer 0) ⟨q, w, l⟩ es ⟨z, v, k⟩ := by
  induction steps generalizing w l with
  | nil => cases world; cases tables; exact .nil _
  | cons node _ ih =>
    cases world with
    | cons active more =>
      cases tables with
      | cons tab tail => exact .cons ⟨node, active, tab.1, tab.2⟩ (ih more tail)

private theorem ready (hm : w.status 0 = .active) (hj : w.status j = .fresh)
    (addr : c.addr < 2 ^ 64) :
    ∃ v, Execution Ready w ((word c j).map Event.action) v ∧ v.status j = .joined ∧ v.status 0 = .finished := by
  have fits : ∃ x : BitVec 64, x.toNat = c.addr := ⟨BitVec.ofNat 64 c.addr, Nat.mod_eq_of_lt addr⟩
  have ne : j ≠ 0 := by rintro rfl; rw [hm] at hj; cases hj
  let p := { w with status := Function.update w.status j .active }
  let u := { p with status := Function.update p.status j .finished }
  let y := { u with status := Function.update u.status j .joined }
  let v := { y with status := Function.update y.status 0 .finished }
  have spawn : Ready w (.sync 0 (.spawn j)) p := by simp [Ready, Protocol.next, hm, hj, p]
  have child : p.status j = .active := by simp [p]
  have stop : Ready p (.sync j .finish) u := by simp [Ready, Protocol.next, child, u]
  have join : Ready u (.sync 0 (.join j)) y := by simp [Ready, Protocol.next, u, p, y, ne.symm, hm]
  have parent : y.status 0 = .active := by simp [y, u, p, ne.symm, hm]
  have done : Ready y (.sync 0 .finish) v := by simp [Ready, Protocol.next, parent, v]
  refine ⟨v, ?_, by simp [v, y, ne], by simp [v]⟩
  exact .cons ⟨hm, fits, rfl⟩ (.cons spawn (.cons ⟨child, fits, rfl⟩ (.cons stop
    (.cons join (.cons ⟨parent, fits, rfl⟩ (.cons ⟨parent, fits, rfl⟩ (.cons done (.nil _))))))))

private theorem tables (ok : l.admits (.alloc 0 c 0)) :
    Execution changeTable l (word c j) ((l.next (.alloc 0 c 0)).next (.free 0 c)) := by
  let k := l.next (.alloc 0 c 0)
  have live : c.addr ∉ k.retired ∧ k.table.lookup c.ticket = some c.block :=
    ⟨ok.1, installed l 0 c 0⟩
  exact .cons ⟨ok, rfl⟩ (.cons ⟨trivial, rfl⟩ (.cons ⟨live, rfl⟩ (.cons ⟨trivial, rfl⟩
    (.cons ⟨trivial, rfl⟩ (.cons ⟨live, rfl⟩ (.cons ⟨live, rfl⟩ (.cons ⟨trivial, rfl⟩ (.nil _))))))))

private def finalBytes (m : Mem) (a : Nat) := writeMem (writeMem (writeMem m a [0]) a [1]) a [0]

private theorem handoff_sc : Execution Protocol.step m ((word c j).map Event.action) (finalBytes m c.addr) := by
  let u := writeMem (writeMem m c.addr [0]) c.addr [1]
  have rd : Protocol.step u (.mem (.load 0 c.addr [1])) u := .load _ _ _ _ (by simp [readMem, u, one])
  exact .cons (SCStep.store ..) (.cons rfl (.cons (SCStep.store ..) (.cons rfl
    (.cons rfl (.cons rd (.cons (SCStep.store ..) (.cons rfl (.nil _))))))))

theorem unchanged {t : Nat} {b : Byte} {n : Mem} (away : ∀ x, x ≠ c.addr → n x = m x)
    (empty : (l.heap m).bytes c.addr = none) (valid : l.table.Valid)
    (gen : c.gen = l.table.next) :
    ((l.next (.alloc t c b)).next (.free t c)).heap n = result (l.heap m) := by
  have keep : l.table.live.filter (fun b => b.generation != c.gen) = l.table.live := by
    apply List.filter_eq_self.mpr
    intro b hb
    simpa [gen] using (valid.1 b hb).2.ne
  unfold Ledger.heap result Ledger.next
  congr 1
  · funext x
    by_cases hx : x = c.addr
    · subst x; simpa [Ledger.heap] using empty.symm
    · simp [hx, away x hx]
  · simp [Cell.block, keep]

theorem inside (q : Cut (Val Nat)) {g : Heap Nat} (ok : Compatible g (q.ledger.heap m) a)
    (live : q.world.status 0 = .active) (newIds : ∀ j ∉ q.site.known, q.world.status j = .fresh)
    (here : q.site.pool.tree Thr.main = some (SSA.Tree.forget ((Std.prog1 (𝔸 := Nat)).den PUnit.unit)))
    (fresh : a ∉ q.site.known) (outside : a ∉ supp (𝔸 := Nat) q.site.pool) (unused : a ∉ q.ledger.retired) :
    ∃ j z n, Execution (Offer 0) q (word ⟨a, q.ledger.table.next⟩ j) z ∧
      Execution Protocol.step m ((word ⟨a, q.ledger.table.next⟩ j).map Event.action) n ∧
      z.ledger.heap n = result (q.ledger.heap m) ∧ z.world.status j = .joined ∧ z.world.status 0 = .finished ∧
      z.site.pool.tree Thr.main = some (SSA.Tree.ret (.num 1)) ∧ z.site.pool.thr.dom = q.site.pool.thr.dom := by
  let c : Cell := ⟨a, q.ledger.table.next⟩
  obtain ⟨j, z, _, hj, issues, done⟩ := handoff_control (c := c) here fresh outside q.site.known
  have fits : a + 1 ≤ 2 ^ 64 := ok.room.1.2.2.2
  obtain ⟨v, go, child, parent⟩ := ready (c := c) live (newIds j hj) fits
  let k := (q.ledger.next (.alloc 0 c 0)).next (.free 0 c)
  have tab : Execution changeTable q.ledger (word c j) k := tables ⟨unused, rfl, ok.room⟩
  have empty : (q.ledger.heap m).bytes a = none := by
    have hn : a ∉ g.dom := fun hx => ok.fresh (Heap.dom_subset_supp _ hx)
    have eq := ok.bytes a
    rw [Heap.val_eq_none hn] at eq
    simpa using eq.symm
  exact ⟨j, ⟨z, v, k⟩, _, combine issues go tab, handoff_sc,
    unchanged (c := c) (n := finalBytes m c.addr) (by intro x hx; simp [finalBytes, one, hx]) empty ok.valid rfl, child, parent, done⟩

theorem empty_mask (h : Alloc.Heap) : (Ledger.mk h.table ∅).heap h.bytes = h := by
  cases h
  simp [Ledger.heap]

theorem closed {g : Heap Nat} {h : Alloc.Heap} (ok : Compatible g h a) :
    ∃ j z n, Execution (Offer 0) (entry g h) (word ⟨a, h.table.next⟩ j) z ∧
      Execution Protocol.step h.bytes ((word ⟨a, h.table.next⟩ j).map Event.action) n ∧
      z.ledger.heap n = result h ∧ z.world.status j = .joined ∧ z.world.status 0 = .finished ∧
      z.site.pool.Done (Val.num 1) := by
  let q := entry g h
  have cert := (RAModelBridge.fork_join_total 0 g).certified
  have pos : 0 < a := ok.room.1.1
  have fresh : a ∉ q.site.known := by
    change a ∉ insert 0 (supp g)
    simp [pos.ne', ok.fresh]
  have outside : a ∉ supp (𝔸 := Nat) q.site.pool := by
    obtain ⟨_, _, _, _, rel, _, sub, _⟩ := cert
    exact fun h => fresh (sub (supp_subset rel.corr.supports h))
  have start := SSA.Tree.forget_supports (SSA.Ref.CTm.supports_den (SSA.Std.prog1 (𝔸 := Nat)) PUnit.unit)
  have mask : q.ledger.heap h.bytes = h := empty_mask h
  have ids : ∀ j ∉ q.site.known, q.world.status j = .fresh := by
    intro j hn
    have ne : j ≠ 0 := fun eq => hn (eq ▸ Finset.mem_insert_self ..)
    simp [q, entry, MixedScheduler.parent, Protocol.initial, ne]
  obtain ⟨j, z, n, go, sc, he, joined, finished, ret, dom⟩ :=
    inside (m := h.bytes) q (mask.symm ▸ ok) rfl ids (St.tree_init_main ⟨_, start⟩) fresh outside (by simp [q, entry])
  rw [mask] at he
  have empty : z.site.pool.thr.dom = ∅ := dom
  refine ⟨j, z, n, go, sc, he, joined, finished, Option.some.inj ret, ?_⟩
  intro u peer hp
  have := FMap.mem_dom_of_eq_some hp
  simp [empty] at this

theorem runs {g : Heap Nat} {h : Alloc.Heap} (ok : Compatible g h a) :
    ∃ j z B d s, let es := word ⟨a, h.table.next⟩ j
      Execution (Offer 0) (entry g h) es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      z.ledger.heap (RA.finalMem s.bytes) = result h ∧
      Path 0 (initial g) h es B d (result h) ∧ d.mem.heap = g ∧ d.pool.Done (.num 1) ∧
      (Std.model Nat).Mt.withSched.Exits (SSA.run (initial g).pool) g B (.num 1) g := by
  obtain ⟨j, z, n, offers, sc, out, _, _, done⟩ := closed ok
  have cert : RAModelBridge.Certified 0 (initial g) := (RAModelBridge.fork_join_total 0 g).certified
  have mask : (entry g h).ledger.heap h.bytes = h := empty_mask h
  have eq : SchedulerRA.agrees ((entry g h).ledger.heap h.bytes).bytes (initial g).mem.heap := by
    rw [mask]
    exact ok.bytes
  obtain ⟨B, d, path, site, _⟩ := source offers sc cert (fresh_start _ _) rfl eq
  rw [mask, out] at path
  have heap : d.mem.heap = g := Heap.ext_val (funext fun x =>
    ((erase path).2.1 x).trans (ok.bytes x).symm)
  have hp : d.pool = z.site.pool := congrArg MixedScheduler.Site.pool site
  have end_ : d.pool.Done (.num 1) := hp.symm ▸ done
  have ex := (exits cert path end_).2
  rw [heap] at ex
  obtain ⟨_, inv⟩ := RangeOwnership.of_certified cert eq
  obtain ⟨s, ra, rfl⟩ := (ra_iff_sc inv offers).mpr sc
  exact ⟨j, z, B, d, s, offers, ra, out, path, heap, end_, ex⟩

theorem retired {h : Alloc.Heap} (valid : h.table.Valid) :
    (result h).table.Dead h.table.next :=
  ⟨Nat.lt_succ_self _, fun b hb => (valid.1 b hb).2.ne⟩

theorem inside_word {start q : Cut (Val Nat)} {pre : List Event} {s : Protocol.RAState Nat}
    {src : MixedScheduler.Source (Val Nat)} {g : Heap Nat}
    (cert : RAModelBridge.Certified 0 src) (hf : FreshClock src)
    (ctrl : MixedScheduler.site src = start.site) (eq : SchedulerRA.agrees (start.ledger.heap m).bytes src.mem.heap)
    (prior : Execution (Offer 0) start pre q)
    (ra : Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m)) (pre.map Event.action) s)
    (ok : Compatible g (q.ledger.heap (RA.finalMem s.bytes)) a)
    (live : q.world.status 0 = .active) (newIds : ∀ j ∉ q.site.known, q.world.status j = .fresh)
    (here : q.site.pool.tree Thr.main = some (SSA.Tree.forget ((Std.prog1 (𝔸 := Nat)).den PUnit.unit)))
    (fresh : a ∉ q.site.known) (unused : a ∉ q.ledger.retired) :
    ∃ j z v B d, let es := pre ++ word ⟨a, q.ledger.table.next⟩ j
      Execution (Offer 0) start es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m)) (es.map Event.action) v ∧
      z.ledger.heap (RA.finalMem v.bytes) = result (q.ledger.heap (RA.finalMem s.bytes)) ∧
      Path 0 src (start.ledger.heap m) es B d (z.ledger.heap (RA.finalMem v.bytes)) ∧
      d.mem.heap = g ∧ d.pool.tree Thr.main = some (SSA.Tree.ret (.num 1)) ∧ d.pool.thr.dom = q.site.pool.thr.dom := by
  obtain ⟨o, inv⟩ := RangeOwnership.of_certified cert eq
  rw [ctrl] at inv
  obtain ⟨sc, _, _, _, out⟩ := ra_prefix inv prior ra
  have outside : a ∉ supp (𝔸 := Nat) q.site.pool := by
    obtain ⟨_, _, _, _, _, src, _⟩ := out
    exact fun h => fresh (src.known (supp_subset src.rel.corr.supports h))
  obtain ⟨j, z, n, offers, mem, ending, _, _, ret, ids⟩ := inside q ok live newIds here fresh outside unused
  have all := Silmaril.Memory.Execution.append prior offers
  have bytes := Silmaril.Memory.Execution.append sc mem
  rw [← List.map_append] at bytes
  obtain ⟨v, run, rfl⟩ := (ra_iff_sc inv all).mpr bytes
  obtain ⟨B, d, path, site, _⟩ := source all bytes cert hf ctrl eq
  have hp : d.pool = z.site.pool := congrArg MixedScheduler.Site.pool site
  have represented := (erase path).2.1
  rw [ending] at represented
  have heap := Heap.ext_val (funext fun x => (represented x).trans (ok.bytes x).symm)
  exact ⟨j, z, v, B, d, all, run, ending, path, heap, hp.symm ▸ ret, hp.symm ▸ ids⟩

theorem join_permission {o r : MixedScheduler.Rights} {c : Cell} {j : Nat}
    (go : Execution MixedScheduler.Transfer o ((word c j).map Event.action) r) :
    ∃ u v, Execution MixedScheduler.Transfer o (((word c j).take 4).map Event.action) u ∧
      u c.addr = .thread j ∧ MixedScheduler.Transfer u (.sync 0 (.join j)) v ∧
      v c.addr = .thread 0 ∧ Execution MixedScheduler.Transfer v (((word c j).drop 5).map Event.action) r := by
  cases go with | cons born go =>
  cases go with | cons spawn go =>
  cases go with | cons put go =>
  cases go with | cons finish go =>
  cases go with | cons join go =>
  refine ⟨_, _, .cons born (.cons spawn (.cons put (.cons finish (.nil _)))), ?_, join, ?_, go⟩
  · have owner := put.2 c.addr (by simp [RaceUB.Covers, span])
    rcases finish c.addr with stays | edge
    · rw [← stays, put.1]; exact owner
    · exact (congrArg Prod.snd edge).symm
  · cases go with | cons read _ => exact read.2 c.addr (by simp [RaceUB.Covers, span])

/-- The raw allocator can reuse the address after the handoff. The new
ticket works, while the old one stays stale. This call is outside the
continuous scheduler word and needs no new source name. -/
theorem reuse {g : Heap Nat} {h : Alloc.Heap} (ok : Compatible g h a) (b : Byte) :
    ∃ k, Calls (result h) (.alloc 0 ⟨a, h.table.next + 1⟩ b) k ∧
      Calls k (.read 0 ⟨a, h.table.next + 1⟩ b) k ∧
      k.check (Cell.mk a h.table.next).ticket .read 1 = .error (.ub .stale) := by
  let c : Cell := ⟨a, h.table.next + 1⟩
  let l : Ledger := ⟨(result h).table, ∅⟩
  let w := l.next (.alloc 0 c b)
  let n := writeMem h.bytes a [b]
  have fresh : l.admits (.alloc 0 c b) := ⟨by simp [l], rfl, ok.room⟩
  have live : w.admits (.read 0 c b) := ⟨by simp [w, l, Ledger.next], installed ..⟩
  have mask : l.heap h.bytes = result h := empty_mask (result h)
  have alloc : Calls (result h) (.alloc 0 c b) (w.heap n) := mask ▸ calls fresh (SCStep.store ..)
  have read : Protocol.step n (.mem (.load 0 a [b])) n := .load _ _ _ _ (by simp [readMem, n, one])
  exact ⟨_, alloc, calls live read, Alloc.dead_check _ _ _ _ ((calls_safe alloc).2 _ (retired ok.valid))⟩

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
