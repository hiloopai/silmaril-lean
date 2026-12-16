module

public import Silmaril.Machine.SQLiteCSL.Mixed.Defs

import Silmaril.Proofs.Machine.SQLiteCSL.Mixed.Port

public section
namespace Silmaril.Machine.SQLiteCSL.Mixed

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer
open Silmaril.SSA.RangeCSL (Agrees slice whole Share)
open _root_.SSA.SepAlg (Join)

variable {key t i : Nat} {refs : ResourceMix.Tickets} {c : Bulk.Call}
  {s : State} {b : Box} {h f w : Bytes}

theorem allowed (own : s.owners key = some t) (dom : Domain b.heap refs c) :
    Bulk.Allowed ((port key refs).policy t (b.heap,s,())) c :=
  Proofs.Machine.SQLiteCSL.Mixed.allowed own dom

theorem execute (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (o : RangeCSL.OwnsCall h c) (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (port key refs).spec t c (b.heap,s,()) = some (.ok c.dst, (result b c).heap,s,()) ∧
    (port key refs).loop t c (b.heap,s,()) = some (.ok c.dst, (result b c).heap,s,()) ∧
    Framed b c h f w (result b c) :=
  Proofs.Machine.SQLiteCSL.Mixed.execute own dom o j hv

theorem copy_triple (l : Mutex.Lock Box) (L : Set R.carrier) (n : Nat)
    (dom : Domain b.heap refs c) (o : RangeCSL.OwnsCall h c)
    (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (applyAt l.key t i (copy l.key t refs c)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (n+1)) (owns i (Framed b c h f w))) :=
  Proofs.Machine.SQLiteCSL.Mixed.copy_triple l L n dom o j hv

theorem live_positive {H : Alloc.Heap} {r : Alloc.Ref} {m : Alloc.Mode} {n : Nat}
    {a : Alloc.Block} (valid : H.table.Valid) (pos : 0 < n) (hc : H.check r m n = .ok a) :
    Live H (some r) m r.address n :=
  Proofs.Machine.SQLiteCSL.Mixed.live_positive valid pos hc

theorem memcpy_domain {d x n : Nat} {q : Share} {old src : Nat → Option (BitVec 8)}
    (dst : Live b.heap refs.dst .write d n) (source : Live b.heap refs.src .read x n)
    (split : Join (slice whole d n old) (slice q x n src) h) :
    Domain b.heap refs ⟨d,.memcpy x,n⟩ ∧ RangeCSL.OwnsCall h ⟨d,.memcpy x,n⟩ :=
  Proofs.Machine.SQLiteCSL.Mixed.memcpy_domain dst source split

theorem memmove_domain {d x n lo len : Nat} (v : Nat → Option (BitVec 8))
    (dst : Live b.heap refs.dst .write d n) (source : Live b.heap refs.src .read x n)
    (hd : lo ≤ d ∧ d+n ≤ lo+len) (hx : lo ≤ x ∧ x+n ≤ lo+len) :
    Domain b.heap refs ⟨d,.memmove x,n⟩ ∧ RangeCSL.OwnsCall (slice whole lo len v)
      ⟨d,.memmove x,n⟩ :=
  Proofs.Machine.SQLiteCSL.Mixed.memmove_domain v dst source hd hx

theorem alloc_iff (op : Alloc.Op) (r : Except Alloc.Fault op.Value)
    (e : Alloc.Event Nat) (H U : Alloc.Heap) (s u : State) :
    (ResourceMix.sqlite key).left t op r e (H,s,()) (U,u,()) ↔
      s.owners key = some t ∧ u = s ∧ e = (t,⟨op,r⟩) ∧
        ∃ c, Alloc.run .sqlite H c op = (r,U) :=
  Proofs.Machine.SQLiteCSL.Mixed.alloc_iff op r e H U s u

theorem alloc_step {n : BitVec 64} {r : Alloc.Ptr} {U : Alloc.Heap} {u : State}
    {e : Alloc.Event Nat} {a : R.carrier} (cell : a i = some b)
    (run : (ResourceMix.sqlite key).left t (.realloc64 b.ptr n) (.ok r) e (b.heap,s,()) (U,u,())) :
    (applyAt key t i (resize n)).step false s a true u
      (Function.update a i (some (stage n.toNat b r U))) :=
  Proofs.Machine.SQLiteCSL.Mixed.alloc_step cell run

theorem free_step {U : Alloc.Heap} {u : State} {e : Alloc.Event Nat}
    {a : R.carrier} (cell : a i = some b)
    (run : (ResourceMix.sqlite key).left t (.free b.ptr) (.ok ()) e (b.heap,s,()) (U,u,())) :
    (applyAt key t i release).step false s a true u
      (Function.update a i (some ⟨U, none, none⟩)) :=
  Proofs.Machine.SQLiteCSL.Mixed.free_step cell run

theorem lock_step {op : SQLiteMutex.Op} {k : Nat} {r e} {a u : Joint}
    (dom : op = .enter (some k) ∨ op = .leave (some k))
    (run : (ResourceMix.sqlite key).right t op r e a u) (w : R.carrier) :
    u.1 = a.1 ∧ (Mutex.call Box t op).step false a.2.1 w true u.2.1 w :=
  Proofs.Machine.SQLiteCSL.Mixed.lock_step dom run w

theorem bulk_step {m : Bulk.Mask} (cmd : (Bulk.api m).Cmd)
    {u : Joint} {r e} {a : R.carrier} (cell : a i = some b) (own : s.owners key = some t)
    (dom : Domain b.heap refs cmd.val)
    (run : ResourceMix.bulkHandler m (guard key) t (refs,cmd) r e (b.heap,s,()) u) :
    r = .ok cmd.val.dst ∧ u = ((result b cmd.val).heap,s,()) ∧
      (applyAt key t i (copy key t refs cmd.val)).step false s a true u.2.1
        (Function.update a i (some (result b cmd.val))) :=
  Proofs.Machine.SQLiteCSL.Mixed.bulk_step cmd cell own dom run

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
      Framed b cmd.val h f w (result b cmd.val) :=
  Proofs.Machine.SQLiteCSL.Mixed.ssa_bulk base k d x n env cmd decode own dom o j hv

end Silmaril.Machine.SQLiteCSL.Mixed
