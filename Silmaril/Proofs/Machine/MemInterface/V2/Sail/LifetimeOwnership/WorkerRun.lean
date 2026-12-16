module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Proofs

open _root_.SSA Nom Ref Std
open MixedScheduler (Site Ready)
open Silmaril.X86.MemoryModel.Tso RaceUB
open LifetimeOwnership.Proofs (combine resume installed changeTable unchanged empty_mask one)
open Silmaril.SSA.MemoryDialects.Typed (continuation)
noncomputable section

private abbrev T := SchedulerRA.Tree (Val Nat)

private def body : T := SSA.Tree.forget ((prog1 (𝔸 := Nat)).den PUnit.unit)
private def wait (i : Nat) : T := SSA.Tree.node ⟨.inr .join, i⟩ (fun _ => body)
private def stop : T := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim
private def retire (a : Nat) : T := SSA.Tree.node ⟨.inl (.inl .free), a⟩ (fun _ => stop)
private def privateByte : T := SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 2⟩ retire

private theorem shape : SSA.Tree.forget (program.den PUnit.unit) =
    (SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim wait (fun _ => privateByte)) : T) := by
  simp only [program, child, CTm.den_fork, CTm.den_join, InfiniteScheduler.den_op, SSA.Tree.bind_node]
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext r
  cases r <;> simp only [wait, privateByte, Sum.elim_inl, Sum.elim_inr] <;> erw [SSA.Tree.forget_node]
  · erw [Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    erw [CTm.den_wk]
    rfl
  · erw [val_numT]
    refine congrArg (SSA.Tree.node _) ?_
    funext a
    unfold retire
    erw [SSA.Tree.forget_node, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    simp only [CTm.den, SSA.Tree.stopT, stop]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext w
    exact PEmpty.elim w

variable {g : Heap Nat} {h : Alloc.Heap} {a b i : Nat} {c : Cell}

private theorem control (hc : Handoff.Compatible g h c.addr) (avoid : Nat) :
    ∃ i z, i ≠ 0 ∧ i ≠ avoid ∧ Execution (Issue 0) (entry g h).site (first c i) z ∧
      z.pool.tree Thr.main = some body ∧ z.pool.thr.dom = ∅ ∧
      z.known = ((entry g h).site.known ∪ {i}) ∪ {c.addr} := by
  let q := (entry g h).site
  have hs := SSA.Tree.forget_supports (CTm.supports_den program PUnit.unit)
  have node : q.pool.tree Thr.main = some (SSA.Tree.forget (program.den PUnit.unit)) :=
    St.tree_init_main ⟨_, hs⟩
  rw [shape] at node
  obtain ⟨i, hi⟩ := Finset.exists_notMem (insert 0 (insert avoid (insert c.addr (q.known ∪ supp q.pool))))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hi
  obtain ⟨nz, ha, ne, known, outside⟩ := hi
  have other : Thr.main ≠ .inl i := fun e => nomatch e
  let u : Site (Val Nat) := ⟨(q.pool.setTree Thr.main (wait i)).addThr i privateByte, q.known ∪ {i}⟩
  have fork : MixedScheduler.Issue 0 q (.sync 0 (.spawn i)) u :=
    .fork (i := Thr.main) node outside known
  have parent : u.pool.tree Thr.main = some (wait i) :=
    (St.tree_addThr_of_ne other _).trans (resume node (.inl i))
  have worker : u.pool.tree (.inl i) = some privateByte :=
    St.tree_addThr_self _ i (continuation node (.inr .unit))
  have fresh : c.addr ∉ u.known := by
    change c.addr ∉ insert 0 (supp g) ∪ {i}
    have pos : 0 < c.addr := hc.room.1.1
    simp [hc.fresh, pos.ne', Ne.symm ne]
  have absent : c.addr ∉ supp (𝔸 := Nat) u.pool := by
    obtain ⟨_, inv⟩ := RangeOwnership.of_certified (certified g) hc.bytes
    obtain ⟨_, _, _, _, _, _, _, inv', _⟩ := RangeOwnership.block_permissions inv
      (.cons fork (.nil _)) (.cons rfl (.nil h.bytes))
    exact fun he => fresh (inv'.known (supp_subset inv'.rel.corr.supports he))
  let v : Site (Val Nat) := ⟨u.pool.setTree (.inl i) (retire c.addr), u.known ∪ {c.addr}⟩
  have born : Issue 0 u (.alloc i c 2) v := .alloc (i := .inl i) (b := 2) worker fresh absent
  have made : v.pool.tree (.inl i) = some (retire c.addr) := resume worker c.addr
  let w : Site (Val Nat) := ⟨v.pool.setTree (.inl i) stop, v.known⟩
  have free : Issue 0 v (.free i c) w := .free made
  have done : w.pool.tree (.inl i) = some stop := resume made .unit
  have pending : w.pool.tree Thr.main = some (wait i) :=
    (St.tree_setTree_of_ne other _).trans ((St.tree_setTree_of_ne other _).trans parent)
  have mode : w.pool.mode i = some .joinable :=
    (St.mode_setTree ..).trans ((St.mode_setTree ..).trans (St.mode_addThr_self ..))
  have ack : Issue 0 w (.sync i .finish) w := .sync (.finish done (.inr ⟨_, rfl⟩))
  let z : Site (Val Nat) := ⟨(w.pool.setTree Thr.main body).dropThr i, w.known⟩
  have join : Issue 0 w (.sync 0 (.join i)) z :=
    .sync (.join pending (St.joinReady_iff.mpr ⟨mode, _, done, .inr ⟨_, rfl⟩⟩))
  have here : z.pool.tree Thr.main = some body := (St.tree_dropThr_of_ne other).trans (resume pending .unit)
  refine ⟨i, z, nz, ha, .cons (.sync fork) (.cons born (.cons free (.cons ack (.cons join (.nil _))))),
    here, ?_, rfl⟩
  have empty : q.pool.thr.dom = ∅ := rfl
  simp [z, w, v, u, St.thr_dom_setTree, St.thr_dom_dropThr, St.thr_dom_addThr, empty]

private theorem ready (nz : i ≠ 0) (fits : c.addr < 2 ^ 64) :
    ∃ w, Execution Ready MixedScheduler.parent ((first c i).map Event.action) w ∧
      w.status 0 = .active ∧ (∀ j, j ≠ 0 → j ≠ i → w.status j = .fresh) := by
  have addr : ∃ x : BitVec 64, x.toNat = c.addr := ⟨BitVec.ofNat 64 c.addr, Nat.mod_eq_of_lt fits⟩
  let p := MixedScheduler.parent
  let u := { p with status := Function.update p.status i .active }
  let v := { u with status := Function.update u.status i .finished }
  let w := { v with status := Function.update v.status i .joined }
  have spawn : Ready p (.sync 0 (.spawn i)) u := by
    simp [Ready, p, u, MixedScheduler.parent, Protocol.initial, Protocol.next, nz]
  have active : u.status i = .active := by simp [u]
  have ack : Ready u (.sync i .finish) v := by simp [Ready, Protocol.next, active, v]
  have join : Ready v (.sync 0 (.join i)) w := by
    simp [Ready, Protocol.next, w, v, u, p, MixedScheduler.parent, Protocol.initial, nz.symm]
  refine ⟨w, .cons spawn (.cons ⟨active, addr, rfl⟩ (.cons ⟨active, addr, rfl⟩
    (.cons ack (.cons join (.nil _))))), ?_, ?_⟩
  · simp [w, v, u, p, MixedScheduler.parent, Protocol.initial, nz.symm]
  · intro j ne other
    simp [w, v, u, p, MixedScheduler.parent, Protocol.initial, ne, other]

private theorem first_word (ok : Handoff.Compatible g h a) (next : Handoff.Compatible g h b) (ne : a ≠ b) :
    ∃ i q n, let pre := first ⟨a, h.table.next⟩ i
      Execution (Offer 0) (entry g h) pre q ∧ Execution Protocol.step h.bytes (pre.map Event.action) n ∧
      q.ledger.heap n = Handoff.result h ∧ q.world.status 0 = .active ∧
      (∀ j ∉ q.site.known, q.world.status j = .fresh) ∧ q.site.pool.tree Thr.main = some body ∧
      q.site.pool.thr.dom = ∅ ∧ b ∉ q.site.known ∧ b ∉ q.ledger.retired := by
  let c : Cell := ⟨a, h.table.next⟩
  let l := (entry g h).ledger
  obtain ⟨i, z, nz, other, path, tree, dom, known⟩ := control (c := c) ok b
  obtain ⟨w, prot, main, ids⟩ := ready (c := c) nz ok.room.1.2.2.2
  let k := (l.next (.alloc i c 2)).next (.free i c)
  have born : l.admits (.alloc i c 2) := ⟨by simp [l, entry], rfl, ok.room⟩
  have live : (l.next (.alloc i c 2)).admits (.free i c) :=
    ⟨by simp [Ledger.next, l, entry], installed l i c 2⟩
  have tab : Execution changeTable l (first c i) k := .cons ⟨trivial, rfl⟩
    (.cons ⟨born, rfl⟩ (.cons ⟨live, rfl⟩ (.cons ⟨trivial, rfl⟩ (.cons ⟨trivial, rfl⟩ (.nil _)))))
  let n := writeMem (writeMem h.bytes a [2]) a [0]
  have mem : Execution Protocol.step h.bytes ((first c i).map Event.action) n :=
    .cons rfl (.cons (SCStep.store ..) (.cons (SCStep.store ..) (.cons rfl (.cons rfl (.nil _)))))
  have mask : l.heap h.bytes = h := empty_mask h
  have empty : (l.heap h.bytes).bytes a = none := by
    rw [mask]
    have hn : a ∉ g.dom := fun hx => ok.fresh (Heap.dom_subset_supp _ hx)
    have eq := ok.bytes a
    rw [Heap.val_eq_none hn] at eq
    simpa using eq.symm
  have out : k.heap n = Handoff.result (l.heap h.bytes) :=
    unchanged (c := c) (by intro x hx; change x ≠ a at hx; simp [n, one, hx]) empty ok.valid rfl
  rw [mask] at out
  change z.known = (insert 0 (supp g) ∪ {i}) ∪ {a} at known
  refine ⟨i, ⟨z, w, k⟩, n, combine path prot tab, mem, out, main, ?_, tree, dom, ?_, ?_⟩
  · intro j fresh
    simp only [known, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at fresh
    exact ids _ fresh.1.1.1 fresh.1.2
  · have pos : 0 < b := next.room.1.1
    simp [known, pos.ne', next.fresh, other.symm, ne.symm]
  · simp [k, Ledger.next, l, entry, c, ne.symm]

theorem runs (ok : Handoff.Compatible g h a) (next : Handoff.Compatible g h b) (ne : a ≠ b) :
    ∃ i j z s B d, let es := word a b h.table.next i j
      Execution (Offer 0) (entry g h) es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      Execution Buffered (xembed h.bytes) es (xembed (RA.finalMem s.bytes)) ∧
      z.ledger.heap (RA.finalMem s.bytes) = Handoff.result (Handoff.result h) ∧
      Path 0 (initial g) h es B d (Handoff.result (Handoff.result h)) ∧
      d.mem.heap = g ∧ d.pool.Done (.num 1) ∧
      (Std.model Nat).Mt.withSched.Exits (SSA.run (initial g).pool) g B (.num 1) g := by
  have cert := certified g
  have mask : (entry g h).ledger.heap h.bytes = h := empty_mask h
  have eq : SchedulerRA.agrees ((entry g h).ledger.heap h.bytes).bytes (initial g).mem.heap := by
    rw [mask]; exact ok.bytes
  obtain ⟨_, inv⟩ := RangeOwnership.of_certified cert eq
  obtain ⟨i, q, n, pre, sc, out, live, ids, here, dom, fresh, unused⟩ := first_word ok next ne
  have calls := (calls_word pre).mpr ⟨n, sc, out.symm⟩
  rw [mask] at calls
  have hc : Handoff.Compatible g (Handoff.result h) b :=
    ⟨next.bytes, (table_safe calls).1 ok.valid, next.fresh, next.room⟩
  have gen : q.ledger.table.next = h.table.next + 1 := congrArg (fun k : Alloc.Heap => k.table.next) out
  obtain ⟨s, ra, rfl⟩ := (ra_iff_sc inv pre).mpr sc
  obtain ⟨j, z, v, B, d, go, all, ending, path, heap, main, peers⟩ :=
    Handoff.inside_word cert (fresh_start _ _) rfl eq pre ra (out.symm ▸ hc) live ids here fresh unused
  rw [gen] at go all path
  rw [out] at ending
  rw [mask, ending] at path
  have fifo := (tso_iff_sc inv go).mpr (ra_prefix inv go all).1
  have done : d.pool.Done (.num 1) := by
    refine ⟨Option.some.inj main, ?_⟩
    intro k peer hp
    have := FMap.mem_dom_of_eq_some hp
    simp [peers, dom] at this
  have ex := (exits cert path done).2
  rw [heap] at ex
  exact ⟨i, j, z, v, B, d, go, all, fifo, ending, path, heap, done, ex⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Proofs
