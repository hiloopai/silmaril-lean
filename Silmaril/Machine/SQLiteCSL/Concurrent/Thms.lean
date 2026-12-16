module

public import Silmaril.Machine.SQLiteCSL.Concurrent.Defs

import Silmaril.Proofs.Machine.SQLiteCSL.Concurrent.Bytes

public section
namespace Silmaril.Machine.SQLiteCSL.Concurrent

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer
open Silmaril.Machine.SQLiteCSL.Mixed
open Silmaril.Machine.SQLiteCSL.Clients
open Silmaril.SSA.RangeCSL (Agrees slice whole Share)
open Silmaril.X86.MemoryModel.Tso (Mem)
open _root_.SSA.SepAlg (Join)
open _root_.SSA.Ref (Model ThrModel CAssn)
open _root_.SSA (LPart)
open Silmaril.SSA.RangeCSL (bytes assertion_star)
open scoped _root_.SSA.ProdAlg Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

variable {key t : Nat} {refs : ResourceMix.Tickets} {c : Bulk.Call}
  {s : State} {b : Box} {h f w : Bytes}

theorem mapped_allowed (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (mapped : Mapped b c) :
    Bulk.Allowed (Bulk.SC.checked (policy key t refs b s) b.heap.bytes) c :=
  Proofs.Machine.SQLiteCSL.Concurrent.mapped_allowed own dom mapped

theorem interleaved (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (mapped : Mapped b c) (o : RangeCSL.OwnsCall h c) (u : Mem) :
    RangeCSL.Interleaving.execution t c h b.heap.bytes u ↔
      RangeCSL.Interleaving.Same h (result b c).heap.bytes u :=
  Proofs.Machine.SQLiteCSL.Concurrent.interleaved own dom mapped o u

theorem append_interleaved (own : s.owners key = some t) (a : Append) (hb : b.ready)
    (fast : a.fast b) (mapped : Mapped b a.cmd) {q : Share} {old src : Mem}
    (split : Join (slice whole a.dst.address a.count old) (slice q a.source.address a.count src) h)
    {u : Mem} (run : RangeCSL.Interleaving.execution t a.cmd h b.heap.bytes u) :
    ∀ j < a.count, u (a.dst.address+j) = b.heap.bytes (a.source.address+j) :=
  Proofs.Machine.SQLiteCSL.Concurrent.append_interleaved own a hb fast mapped split run

theorem native_and_process (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (o : RangeCSL.OwnsCall h c) (j : Join h f w) (hv : Agrees w b.heap.bytes)
    {S : Type} (bank : S → Set Bytes) :
    let p := policy key t refs b s
    let spec := RangeCSL.Concurrent.spec some p
    h ∈ spec.pre c h ∧ RangeCSL.after some c h ∈ spec.post c h (.ok c.dst) ∧
    (RangeCSL.Concurrent.machine some p).step ⟨.bulk,c⟩ w =
      some {_root_.SSA.Nom.Res.mk ∅ (Bulk.Outcome.ok c.dst, RangeCSL.after some c w)} ∧
    (RangeCSL.Process.call some p c).Triple bank {h}
      (fun r => {v | r = .ok c.dst ∧ v = RangeCSL.after some c h}) ∧
    Framed b c h f w (result b c) :=
  Proofs.Machine.SQLiteCSL.Concurrent.native_and_process own dom o j hv bank

theorem append_assertion {sig : _root_.SSA.Sig} {I : Model Nat sig Bytes}
    {Γ : _root_.SSA.Ctx sig} (T : ThrModel I) (F : CAssn T Γ) (γ : I.env Γ)
    (p : LPart Nat Bytes T.Fml) (own : s.owners key = some t)
    (a : Append) (hb : b.ready) (fast : a.fast b) (q : Share) (old src : Mem)
    (pre : p ∈ (((bytes T whole a.dst.address a.count old).star
      (bytes T q a.source.address a.count src)).star F).sat γ)
    (hv : Agrees p.1.1 b.heap.bytes) :
    let out := fun x => src (a.source.address + (x - a.dst.address))
    let p' := ((RangeCSL.after some a.cmd p.1.1, p.1.2), p.2)
    (port key a.refs).loop t a.cmd (b.heap,s,()) =
      some (.ok a.dst.address, (result b a.cmd).heap,s,()) ∧
    p' ∈ (((bytes T whole a.dst.address a.count out).star
      (bytes T q a.source.address a.count src)).star F).sat γ ∧
    Agrees p'.1.1 (result b a.cmd).heap.bytes :=
  Proofs.Machine.SQLiteCSL.Concurrent.append_assertion T F γ p own a hb fast q old src pre hv

end Silmaril.Machine.SQLiteCSL.Concurrent
