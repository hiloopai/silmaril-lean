module

public import Silmaril.Machine.SQLiteCSL.Clients.Defs

import Silmaril.Proofs.Machine.SQLiteCSL.Clients.Examples

public section
namespace Silmaril.Machine.SQLiteCSL.Clients

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer
open Silmaril.Machine.SQLiteCSL.Mixed
open Silmaril.SSA.RangeCSL (Agrees slice whole Share)
open _root_.SSA.SepAlg (Join)

variable {key t i : Nat} {s : State} {b : Box} {h f w : Bytes}

theorem append_checked (a : Append) (hb : b.ready) (fast : a.fast b) :
    Live b.heap (some a.dst) .write a.dst.address a.count ∧
      Live b.heap (some a.source) .read a.source.address a.count :=
  Proofs.Machine.SQLiteCSL.Clients.append_checked a hb fast

theorem append_output (a : Append) (b : Box) : a.output b (result b a.cmd) :=
  Proofs.Machine.SQLiteCSL.Clients.append_output a b

theorem append_triple (a : Append) (hb : b.ready) (fast : a.fast b)
    (l : Mutex.Lock Box) (L : Set R.carrier) (n : Nat) {q : Share} {old src : Nat → Option (BitVec 8)}
    (split : Join (slice whole a.dst.address a.count old) (slice q a.source.address a.count src) h)
    (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (applyAt l.key t i (copy l.key t a.refs a.cmd)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (n+1))
        (owns i (fun u => Framed b a.cmd h f w u ∧ u.ready ∧ a.output b u))) :=
  Proofs.Machine.SQLiteCSL.Clients.append_triple a hb fast l L n split j hv

theorem clear_normal (n : BitVec 64) (own : s.owners key = some t)
    {old : Box} (hr : Resized n.toNat old b) :
    ∃ u, clear key t n s b () = some u ∧ Initialized n u :=
  Proofs.Machine.SQLiteCSL.Clients.clear_normal n own hr

theorem scratch_triple (l : Mutex.Lock Box) (L : Set R.carrier) (n : BitVec 64) (d : Nat) :
    (scratch l t i n).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (d+1)) (owns i Box.ready))
      (fun _ => R.sep (Mutex.ticket l t (d+1)) (owns i (Initialized n))) :=
  Proofs.Machine.SQLiteCSL.Clients.scratch_triple l L n d

theorem guarded_scratch (l : Mutex.Lock Box) (n : BitVec 64) :
    (Mutex.critical l t (scratch l t i n)).Triple (Mutex.bank l (owns i Box.ready))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) :=
  Proofs.Machine.SQLiteCSL.Clients.guarded_scratch l n

theorem observed_run (l : Mutex.Lock Box) (n : BitVec 64) (r : Alloc.Ref) (u : Joint)
    {a : Silmaril.Logic.Separation.FirstOrder.Store Box} (cell : a i = some b)
    (run : observed l.key t b n r s u) :
    let m := Mutex.critical l t (scratch l t i n)
    ∃ z, m.Reaches (m.start,s,a) z ∧ m.exits z.1 () ∧ z.2.1 = u.2.1 ∧
      z.2.2 = Function.update a i (some (stage n.toNat b (some r) u.1)) :=
  Proofs.Machine.SQLiteCSL.Clients.observed_run l n r u cell run

theorem observed_example :
    let b : Box := ⟨Alloc.empty,none,none⟩
    let r : Alloc.Ref := {base := 8, generation := 0}
    ∃ u, observed 0 0 b 8 r SQLiteMutex.initial u ∧
      u.1.bytes 8 = some 0 ∧ u.1.bytes 15 = some 0 ∧ u.2.1.slot 0 = .idle .fixed :=
  Proofs.Machine.SQLiteCSL.Clients.observed_example

theorem observed_frame (l : Mutex.Lock Box) (n : BitVec 64) (r : Alloc.Ref) (u : Joint)
    {a : Silmaril.Logic.Separation.FirstOrder.Store Box} {F : Set R.carrier}
    (cell : a i = some b)
    (start : a ∈ R.sep (R.sep (Mutex.ticket l t 0) F) (Mutex.bank l (owns i Box.ready) s))
    (run : observed l.key t b n r s u) :
    Function.update a i (some (stage n.toNat b (some r) u.1)) ∈
      R.sep (R.sep (Mutex.ticket l t 0) F) (Mutex.bank l (owns i Box.ready) u.2.1) :=
  Proofs.Machine.SQLiteCSL.Clients.observed_frame l n r u cell start run

theorem append_points (a : Append) (hb : b.ready) (fast : a.fast b)
    (l : Mutex.Lock Box) (L : Set R.carrier) (n : Nat) {q : Share} {old src : Nat → Option (BitVec 8)}
    (split : h ∈ _root_.SSA.SepAlg.star
      (Silmaril.SSA.RangeCSL.points whole a.dst.address old a.count)
      (Silmaril.SSA.RangeCSL.points q a.source.address src a.count))
    (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (applyAt l.key t i (copy l.key t a.refs a.cmd)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (n+1))
        (owns i (fun u => Framed b a.cmd h f w u ∧ u.ready ∧ a.output b u))) :=
  Proofs.Machine.SQLiteCSL.Clients.append_points a hb fast l L n split j hv

end Silmaril.Machine.SQLiteCSL.Clients
