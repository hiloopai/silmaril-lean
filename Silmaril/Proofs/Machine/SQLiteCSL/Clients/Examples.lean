module

public import Silmaril.Machine.SQLiteCSL.Clients.Defs

public section
namespace Silmaril.Proofs.Machine.SQLiteCSL.Clients

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer
open Silmaril.Machine.SQLiteCSL.Mixed
open Silmaril.Machine.SQLiteCSL.Clients
open Silmaril.SSA.RangeCSL (Agrees slice whole Share)
open _root_.SSA.SepAlg (Join)

variable {key t i : Nat} {s : State} {b : Box} {h f w : Bytes}

theorem append_checked (a : Append) (hb : b.ready) (fast : a.fast b) :
    Live b.heap (some a.dst) .write a.dst.address a.count ∧
      Live b.heap (some a.source) .read a.source.address a.count := by
  obtain ⟨_, pos, bound, _, ⟨x, dst⟩, y, src⟩ := fast
  have hc : b.heap.check a.dst .write a.count = .ok x := by
    have lookup : b.heap.table.lookup a.dst = b.heap.table.lookup a.text := rfl
    have perm := (Alloc.checked_live dst).2.2.2.1
    have le := (Alloc.checked_live dst).2.2.2.2.1
    have fits : a.dst.offset + a.count ≤ x.capacity := by
      unfold Append.len at bound
      change a.text.offset + a.used + a.count ≤ x.capacity
      omega
    have found : b.heap.table.lookup a.text = some x := by
      unfold Alloc.Heap.check at dst
      split at dst <;> grind
    have p : a.dst.permits .write = true := perm
    simp [Alloc.Heap.check, lookup, found, p, fits]
  exact ⟨live_positive hb.1 pos hc, live_positive hb.1 pos src⟩

theorem append_output (a : Append) (b : Box) : a.output b (result b a.cmd) := by
  intro j
  have addr : a.dst.address = a.text.address + a.used := by
    simp [Append.dst, Alloc.Ref.address, Alloc.Ref.advance, Nat.add_assoc]
  simp only [result, Append.cmd, Bulk.paint, Bulk.Op.input, Bulk.Input.get, addr,
    Nat.add_zero, Nat.add_assoc, Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left,
    Nat.add_sub_add_left, Append.len]
  rfl

theorem append_triple (a : Append) (hb : b.ready) (fast : a.fast b)
    (l : Mutex.Lock Box) (L : Set R.carrier) (n : Nat) {q : Share} {old src : Nat → Option (BitVec 8)}
    (split : Join (slice whole a.dst.address a.count old) (slice q a.source.address a.count src) h)
    (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (applyAt l.key t i (copy l.key t a.refs a.cmd)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (n+1))
        (owns i (fun u => Framed b a.cmd h f w u ∧ u.ready ∧ a.output b u))) := by
  obtain ⟨dst, source⟩ := append_checked a hb fast
  obtain ⟨dom, own⟩ := memcpy_domain (refs := a.refs) dst source split
  refine (copy_triple l L n dom own j hv).consequence le_rfl ?_
  rintro _ _ ⟨_, _, g, tick, u, frame, eq⟩
  have eu := frame.1
  subst u
  exact ⟨_, _, g, tick, _, ⟨frame, hb, append_output a b⟩, eq⟩

theorem clear_normal (n : BitVec 64) (own : s.owners key = some t)
    {old : Box} (hr : Resized n.toNat old b) :
    ∃ u, clear key t n s b () = some u ∧ Initialized n u := by
  obtain ⟨hb, _, post⟩ := hr
  cases e : b.reply with
  | none => exact ⟨b, by simp [clear, e], hb, by simp [e]⟩
  | some r =>
    rw [e] at post
    obtain ⟨saved, pos, _, ⟨block, hc⟩, _⟩ := post
    have dom : Domain b.heap ⟨some r, none⟩ (fill r n) :=
      ⟨live_positive hb.1 pos hc, (fun _ g => nomatch g), fun _ g => nomatch g⟩
    have spec : (port key ⟨some r, none⟩).spec t (fill r n) (b.heap,s,()) =
        some (.ok r.address, (result b (fill r n)).heap,s,()) :=
      (Bulk.spec_ok ..).mpr ⟨allowed own dom, rfl, rfl⟩
    refine ⟨result b (fill r n), ?_, hb, ?_⟩
    · unfold clear
      rw [e]
      simp only [copy, spec]
      rfl
    · intro r' eq
      change b.reply = some r' at eq
      cases Option.some.inj (e.symm.trans eq)
      refine ⟨saved, ?_⟩
      intro j hj
      simp [result, fill, Bulk.paint, Bulk.Op.input, Bulk.Input.get, hj]

theorem scratch_triple (l : Mutex.Lock Box) (L : Set R.carrier) (n : BitVec 64) (d : Nat) :
    (scratch l t i n).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (d+1)) (owns i Box.ready))
      (fun _ => R.sep (Mutex.ticket l t (d+1)) (owns i (Initialized n))) := by
  let Q := fun u => ∃ b, Resized n.toNat b u
  refine (apply_rule (resize n) l L t i d Box.ready Q ?_).seq
    (apply_rule (clear l.key t n) l L t i d Q (Initialized n) ?_)
  · intro s b c _ hb
    obtain ⟨u, e, post⟩ := resize_normal n s b hb c
    exact ⟨u, e, b, post⟩
  · rintro s b _ own ⟨old, post⟩
    exact clear_normal n own post

theorem guarded_scratch (l : Mutex.Lock Box) (n : BitVec 64) :
    (Mutex.critical l t (scratch l t i n)).Triple (Mutex.bank l (owns i Box.ready))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) := by
  have h := scratch_triple (t := t) (i := i) l (owns i Box.ready) n 0
  refine (Mutex.first l _ t).seq ((h.consequence le_rfl ?_).seq (Mutex.last l _ t))
  rintro _ _ ⟨_, _, j, tick, u, h, eq⟩
  exact ⟨_, _, j, tick, u, h.1, eq⟩

theorem observed_run (l : Mutex.Lock Box) (n : BitVec 64) (r : Alloc.Ref) (u : Joint)
    {a : Silmaril.Logic.Separation.FirstOrder.Store Box} (cell : a i = some b)
    (run : observed l.key t b n r s u) :
    let m := Mutex.critical l t (scratch l t i n)
    ∃ z, m.Reaches (m.start,s,a) z ∧ m.exits z.1 () ∧ z.2.1 = u.2.1 ∧
      z.2.2 = Function.update a i (some (stage n.toNat b (some r) u.1)) := by
  have path := (ResourceMix.Dialect.compile_iff ..).mp run
  obtain ⟨x, enter, y, resize, v, init, z, leave, eq⟩ := path
  change z = u at eq
  subst z
  change (ResourceMix.sqlite l.key).right t (.enter (some l.key)) () _ _ x at enter
  change (ResourceMix.sqlite l.key).left t (.realloc64 b.ptr n) (.ok (some r)) _ x y at resize
  change ResourceMix.bulkHandler Bulk.Mask.all (Mixed.guard l.key) t
    (⟨some r,none⟩,⟨fill r n,rfl⟩) (.ok r.address) _ y v at init
  change (ResourceMix.sqlite l.key).right t (.leave (some l.key)) () _ v u at leave
  obtain ⟨hx, step₁⟩ := lock_step (.inl rfl) enter a
  rcases x with ⟨H, sx, ⟨⟩⟩
  change H = b.heap at hx
  subst H
  rcases y with ⟨Y, sy, ⟨⟩⟩
  rcases v with ⟨B, sv, ⟨⟩⟩
  have step₂ := alloc_step cell resize
  let b' := stage n.toNat b (some r) Y
  let a' := Function.update a i (some b')
  let a'' := Function.update a' i (some (stage n.toNat b (some r) B))
  obtain ⟨hu, step₄⟩ := lock_step (.inr rfl) leave a''
  have spec : (port l.key ⟨some r,none⟩).spec t (fill r n) (Y,sy,()) =
      some (.ok r.address,B,sv,()) := init.2
  obtain ⟨g, _, hv⟩ := (Bulk.spec_ok ..).mp spec
  have own : sy.owners l.key = some t := by
    have access := g.access
    simpa [port, ResourceMix.port, Mixed.guard, ResourceMix.sqliteGuard] using access
  have step₃ : (applyAt l.key t i (clear l.key t n)).step false sy a' true sv a'' := by
    refine ⟨rfl, rfl, congrArg (fun z : Joint => z.2.1) hv, own, b', (), _, ?_, ?_, rfl⟩
    · simp [a']
    · change copy l.key t ⟨some r,none⟩ (fill r n) sy b' () = _
      unfold copy
      change (port l.key ⟨some r,none⟩).spec t (fill r n) (b'.heap,sy,()) = _ at spec
      rw [spec]
      rfl
  refine ⟨(.inr (.inr true),u.2.1,a''), ?_, rfl, rfl, ?_⟩
  · refine Relation.ReflTransGen.head (b := (Sum.inl true,sx,a)) step₁ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inr (Sum.inl (Sum.inl false)),sx,a))
      ⟨rfl,rfl,rfl,rfl⟩ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inr (Sum.inl (Sum.inl true)),sy,a')) step₂ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inr (Sum.inl (Sum.inr false)),sy,a'))
      ⟨rfl,rfl,rfl,rfl⟩ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inr (Sum.inl (Sum.inr true)),sv,a'')) step₃ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inr (Sum.inr false),sv,a'')) ⟨rfl,rfl,rfl,rfl⟩ ?_
    exact .single step₄
  · change u.1 = B at hu
    simp [a'', a', hu]
    rfl

theorem observed_example :
    let b : Box := ⟨Alloc.empty,none,none⟩
    let r : Alloc.Ref := {base := 8, generation := 0}
    ∃ u, observed 0 0 b 8 r SQLiteMutex.initial u ∧
      u.1.bytes 8 = some 0 ∧ u.1.bytes 15 = some 0 ∧ u.2.1.slot 0 = .idle .fixed := by
  let c : Alloc.Choice := {layout := ⟨8,8⟩}
  let r : Alloc.Ref := {base := 8, generation := 0}
  let s := SQLiteMutex.initial (T := Nat)
  let enter := SQLiteMutex.Edit.acquire (s := s) (t := 0) 0 .fixed rfl
  let held := enter.apply
  let leave := SQLiteMutex.Edit.release (s := held) (t := 0) 0 .fixed rfl
  let h := Alloc.empty.install c.layout 8 (fun _ => none)
  let h' := (result ⟨h,some r,some r⟩ (fill r 8)).heap
  refine ⟨(h',leave.apply,()), ?_, rfl, rfl, rfl⟩
  apply (ResourceMix.Dialect.compile_iff ..).mpr
  refine ⟨(Alloc.empty,held,()), ?_, (h,held,()), ?_, (h',held,()), ?_, _, ?_, rfl⟩
  · exact ⟨⟨true, enter, rfl, rfl, rfl, rfl⟩, by simp [ResourceMix.Guard.activate, ResourceMix.sqliteGuard]⟩
  · apply (alloc_iff (key := 0) (t := 0) (.realloc64 none 8) (.ok (some r)) _ _ _ _ _).mpr
    refine ⟨rfl, rfl, rfl, c, ?_⟩
    have al : Alloc.Policy.sqlite.Allows 8 c := by decide +kernel
    have room : Alloc.empty.table.room c.layout 8 := by decide +kernel
    change Alloc.resize Alloc.empty none 8 (Alloc.Policy.sqlite.select 8 c).layout = _
    simp only [Alloc.Policy.select, ite_eq_left al, Alloc.resize, Alloc.replace,
      Option.elim_none, ite_eq_left room]
    rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨true, leave, rfl, rfl, rfl, rfl⟩, by simp [ResourceMix.Guard.activate, ResourceMix.sqliteGuard]⟩

theorem observed_frame (l : Mutex.Lock Box) (n : BitVec 64) (r : Alloc.Ref) (u : Joint)
    {a : Silmaril.Logic.Separation.FirstOrder.Store Box} {F : Set R.carrier}
    (cell : a i = some b)
    (start : a ∈ R.sep (R.sep (Mutex.ticket l t 0) F) (Mutex.bank l (owns i Box.ready) s))
    (run : observed l.key t b n r s u) :
    Function.update a i (some (stage n.toNat b (some r) u.1)) ∈
      R.sep (R.sep (Mutex.ticket l t 0) F) (Mutex.bank l (owns i Box.ready) u.2.1) := by
  obtain ⟨z, reaches, exits, lock, data⟩ := observed_run l n r u cell run
  have h := ((guarded_scratch l n).sound start reaches).2 () exits
  rw [lock, data] at h
  exact h

theorem append_points (a : Append) (hb : b.ready) (fast : a.fast b)
    (l : Mutex.Lock Box) (L : Set R.carrier) (n : Nat) {q : Share} {old src : Nat → Option (BitVec 8)}
    (split : h ∈ _root_.SSA.SepAlg.star
      (Silmaril.SSA.RangeCSL.points whole a.dst.address old a.count)
      (Silmaril.SSA.RangeCSL.points q a.source.address src a.count))
    (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (applyAt l.key t i (copy l.key t a.refs a.cmd)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (n+1))
        (owns i (fun u => Framed b a.cmd h f w u ∧ u.ready ∧ a.output b u))) := by
  rw [Silmaril.SSA.RangeCSL.points_eq, Silmaril.SSA.RangeCSL.points_eq] at split
  obtain ⟨_, _, rfl, rfl, hs⟩ := split
  exact append_triple a hb fast l L n hs j hv

end Silmaril.Proofs.Machine.SQLiteCSL.Clients
