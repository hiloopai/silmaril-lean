module

public import Silmaril.Machine.SQLiteCSL.Mixed.Defs

public section
namespace Silmaril.Proofs.Machine.SQLiteCSL.Mixed

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer
open Silmaril.Machine.SQLiteCSL.Mixed
open Silmaril.SSA.RangeCSL (Agrees slice whole Share)
open _root_.SSA.SepAlg (Join)

variable {key t i : Nat} {refs : ResourceMix.Tickets} {c : Bulk.Call}
  {s : State} {b : Box} {h f w : Bytes}

theorem allowed (own : s.owners key = some t) (dom : Domain b.heap refs c) :
    Bulk.Allowed ((port key refs).policy t (b.heap,s,())) c := by
  have valid {p mode x n} (hl : Live b.heap p mode x n) :
      ((port key refs).policy t (b.heap,s,())).valid
        (ResourceMix.span (guard key) (b.heap,s,()) mode p) x n = true := by
    obtain ⟨r, a, rfl, eq, lo, hi, ok⟩ := hl
    simp [Bulk.Policy.valid, port, ResourceMix.port, ResourceMix.span,
      ResourceMix.Guard.reserved, Silmaril.Machine.SQLiteCSL.Mixed.guard, ResourceMix.sqliteGuard, eq, ok, Except.isOk]
    exact ⟨⟨lo, hi⟩, rfl⟩
  refine ⟨valid dom.dst, fun x hx => valid (dom.src x hx), dom.separate, ?_⟩
  simp [port, ResourceMix.port, Silmaril.Machine.SQLiteCSL.Mixed.guard, ResourceMix.sqliteGuard, own]

theorem execute (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (o : RangeCSL.OwnsCall h c) (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (port key refs).spec t c (b.heap,s,()) = some (.ok c.dst, (result b c).heap,s,()) ∧
    (port key refs).loop t c (b.heap,s,()) = some (.ok c.dst, (result b c).heap,s,()) ∧
    Framed b c h f w (result b c) := by
  obtain ⟨spec, loop, frame, agree⟩ :=
    RangeCSL.port_rule (port key refs) t (b.heap,s,()) (allowed own dom) o j hv
  exact ⟨spec, loop, rfl, frame, agree⟩

theorem copy_triple (l : Mutex.Lock Box) (L : Set R.carrier) (n : Nat)
    (dom : Domain b.heap refs c) (o : RangeCSL.OwnsCall h c)
    (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (applyAt l.key t i (copy l.key t refs c)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (n+1)) (owns i (Framed b c h f w))) := by
  apply apply_rule
  intro s a _ own eq
  subst a
  obtain ⟨spec, _, post⟩ := execute own dom o j hv
  exact ⟨_, by unfold copy; rw [spec]; rfl, post⟩

theorem live_positive {H : Alloc.Heap} {r : Alloc.Ref} {m : Alloc.Mode} {n : Nat}
    {a : Alloc.Block} (valid : H.table.Valid) (pos : 0 < n) (hc : H.check r m n = .ok a) :
    Live H (some r) m r.address n := by
  obtain ⟨mem, _, eq, _, le, _⟩ := Alloc.checked_live hc
  have bound := (valid.1 a mem).1.2.2.2
  refine ⟨r, a, rfl, rfl, ?_, ?_, hc⟩ <;> unfold Alloc.Ref.address <;> omega

theorem memcpy_domain {d x n : Nat} {q : Share} {old src : Nat → Option (BitVec 8)}
    (dst : Live b.heap refs.dst .write d n) (source : Live b.heap refs.src .read x n)
    (split : Join (slice whole d n old) (slice q x n src) h) :
    Domain b.heap refs ⟨d,.memcpy x,n⟩ ∧ RangeCSL.OwnsCall h ⟨d,.memcpy x,n⟩ := by
  obtain ⟨disj, owned, _⟩ := RangeCSL.memcpy some split
  exact ⟨⟨dst, fun _ e => Option.some.inj e ▸ source,
    fun _ e => Bulk.Op.memcpy.inj e ▸ disj⟩, owned⟩

theorem memmove_domain {d x n lo len : Nat} (v : Nat → Option (BitVec 8))
    (dst : Live b.heap refs.dst .write d n) (source : Live b.heap refs.src .read x n)
    (hd : lo ≤ d ∧ d+n ≤ lo+len) (hx : lo ≤ x ∧ x+n ≤ lo+len) :
    Domain b.heap refs ⟨d,.memmove x,n⟩ ∧ RangeCSL.OwnsCall (slice whole lo len v)
      ⟨d,.memmove x,n⟩ := by
  exact ⟨⟨dst, fun _ e => Option.some.inj e ▸ source, fun _ e => nomatch e⟩,
    (RangeCSL.memmove some lo len v hd hx).1⟩

theorem alloc_iff (op : Alloc.Op) (r : Except Alloc.Fault op.Value)
    (e : Alloc.Event Nat) (H U : Alloc.Heap) (s u : State) :
    (ResourceMix.sqlite key).left t op r e (H,s,()) (U,u,()) ↔
      s.owners key = some t ∧ u = s ∧ e = (t,⟨op,r⟩) ∧
        ∃ c, Alloc.run .sqlite H c op = (r,U) := by
  constructor
  · rintro ⟨ho, _, ⟨_, he, c, hc, hr, hu⟩, eq⟩
    refine ⟨of_decide_eq_true ho, (congrArg Prod.fst eq).symm, he, c, ?_⟩
    unfold Alloc.run Alloc.Policy.select
    rw [ite_eq_left hc]
    exact Prod.ext hr.symm hu.symm
  · rintro ⟨ho, rfl, he, c, hc⟩
    refine ⟨decide_eq_true ho, ?_, ⟨True.intro, he, _, Alloc.select_allows _ _ c,
      (congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩, rfl⟩
    simp [ResourceMix.Guard.commit, ResourceMix.sqliteGuard]

theorem alloc_step {n : BitVec 64} {r : Alloc.Ptr} {U : Alloc.Heap} {u : State}
    {e : Alloc.Event Nat} {a : R.carrier} (cell : a i = some b)
    (run : (ResourceMix.sqlite key).left t (.realloc64 b.ptr n) (.ok r) e (b.heap,s,()) (U,u,())) :
    (applyAt key t i (resize n)).step false s a true u
      (Function.update a i (some (stage n.toNat b r U))) := by
  obtain ⟨own, eq, _, c, hc⟩ := (alloc_iff ..).mp run
  refine ⟨rfl, rfl, eq, own, b, c, _, cell, ?_, rfl⟩
  unfold resize
  rw [hc]
  rfl

theorem free_step {U : Alloc.Heap} {u : State} {e : Alloc.Event Nat}
    {a : R.carrier} (cell : a i = some b)
    (run : (ResourceMix.sqlite key).left t (.free b.ptr) (.ok ()) e (b.heap,s,()) (U,u,())) :
    (applyAt key t i release).step false s a true u
      (Function.update a i (some ⟨U, none, none⟩)) := by
  obtain ⟨own, eq, _, c, hc⟩ := (alloc_iff ..).mp run
  change Alloc.release b.heap b.ptr = (.ok (), U) at hc
  refine ⟨rfl, rfl, eq, own, b, (), _, cell, ?_, rfl⟩
  unfold release
  rw [hc]
  rfl

theorem lock_step {op : SQLiteMutex.Op} {k : Nat} {r e} {a u : Joint}
    (dom : op = .enter (some k) ∨ op = .leave (some k))
    (run : (ResourceMix.sqlite key).right t op r e a u) (w : R.carrier) :
    u.1 = a.1 ∧ (Mutex.call Box t op).step false a.2.1 w true u.2.1 w := by
  refine ⟨?_, Mutex.handler_step t k dom run.1 w⟩
  obtain ⟨_, d, _, _, _, hv⟩ := run.1
  cases he : d.edge <;> simp only [SQLiteMutex.publish, he] at hv
  · exact hv.1
  · exact hv

theorem bulk_step {m : Bulk.Mask} (cmd : (Bulk.api m).Cmd)
    {u : Joint} {r e} {a : R.carrier} (cell : a i = some b) (own : s.owners key = some t)
    (dom : Domain b.heap refs cmd.val)
    (run : ResourceMix.bulkHandler m (guard key) t (refs,cmd) r e (b.heap,s,()) u) :
    r = .ok cmd.val.dst ∧ u = ((result b cmd.val).heap,s,()) ∧
      (applyAt key t i (copy key t refs cmd.val)).step false s a true u.2.1
        (Function.update a i (some (result b cmd.val))) := by
  have spec : (port key refs).spec t cmd.val (b.heap,s,()) =
      some (.ok cmd.val.dst, (result b cmd.val).heap,s,()) :=
    (Bulk.spec_ok ..).mpr ⟨allowed own dom, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.2.symm.trans spec))
  refine ⟨rfl, rfl, rfl, rfl, rfl, own, b, (), _, cell, ?_, rfl⟩
  unfold copy
  rw [spec]
  rfl

theorem ssa_bulk {m : Bulk.Mask} {Φ : Type} (base : Bulk.SSA.Instr Φ Joint)
    (k : Bulk.SSA.Prim m) (d x n : Nat)
    (env : Silmaril.Isotope.LambdaSSA.Semantics.Env Silmaril.Sail.BitVec.Atom)
    (cmd : (Bulk.api m).Cmd)
    (decode : Bulk.SSA.decode k (.pair (env d) (.pair (env x) (env n))) = some cmd)
    (own : s.owners key = some t) (dom : Domain b.heap refs cmd.val)
    (o : RangeCSL.OwnsCall h cmd.val) (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    let X := Bulk.attach m (ResourceMix.joint.obj (ResourceMix.sqlite key)) (port key refs)
    (∀ r u, Silmaril.Isotope.LambdaSSA.Semantics.Tm.Eval (Bulk.SSA.instr X t base) env
      (Bulk.SSA.lower k d x n) (b.heap,s,()) r u ↔
        r = Bulk.SSA.result cmd.val.dst ∧ u = ((result b cmd.val).heap,s,())) ∧
      Framed b cmd.val h f w (result b cmd.val) := by
  obtain ⟨ev, g, a⟩ := RangeCSL.ssa_rule (ResourceMix.joint.obj (ResourceMix.sqlite key))
    (port key refs) t base k d x n env (b.heap,s,()) cmd decode (allowed own dom) o j hv
  exact ⟨ev, rfl, g, a⟩

end Silmaril.Proofs.Machine.SQLiteCSL.Mixed
