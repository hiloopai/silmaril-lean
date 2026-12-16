module

public import Silmaril.Machine.SQLiteCSL.Mutex.Defs
public import Silmaril.SSA.SQLiteCSL.Thms

import Silmaril.Proofs.Machine.SQLiteCSL.Mutex.Protocol

public section
namespace Silmaril.Machine.SQLiteCSL.Mutex

open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation
open Silmaril.Logic.Separation.FirstOrder
open Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex

variable {V : Type} (l : Lock V) (L : Set (Store V)) (t : Nat)

theorem first :
    (enter l t).Triple (bank l L) (ticket l t 0)
      (fun _ => (resource V).sep (ticket l t 1) L) :=
  Proofs.Machine.SQLiteCSL.Mutex.first l L t

theorem last :
    (Silmaril.Machine.SQLiteCSL.Mutex.leave l t).Triple (bank l L)
      ((resource V).sep (ticket l t 1) L) (fun _ => ticket l t 0) :=
  Proofs.Machine.SQLiteCSL.Mutex.last l L t

theorem reenter (h : l.kind = .dynamic true) (n : Nat) (P : Set (Store V)) :
    (enter l t).Triple (bank l L) ((resource V).sep (ticket l t (n+1)) P)
      (fun _ => (resource V).sep (ticket l t (n+2)) P) :=
  Proofs.Machine.SQLiteCSL.Mutex.reenter l L t h n P

theorem unwind (h : l.kind = .dynamic true) (n : Nat) (P : Set (Store V)) :
    (Silmaril.Machine.SQLiteCSL.Mutex.leave l t).Triple (bank l L)
      ((resource V).sep (ticket l t (n+2)) P) (fun _ => (resource V).sep (ticket l t (n+1)) P) :=
  Proofs.Machine.SQLiteCSL.Mutex.unwind l L t h n P

theorem guarded {P Q : Set (Store V)} {body : Process (resource V) (State Nat) Unit}
    (hb : body.Triple (bank l L) ((resource V).sep (ticket l t 1) ((resource V).sep L P))
      (fun _ => (resource V).sep (ticket l t 1) ((resource V).sep L Q))) :
    (critical l t body).Triple (bank l L) ((resource V).sep (ticket l t 0) P)
      (fun _ => (resource V).sep (ticket l t 0) Q) :=
  Proofs.Machine.SQLiteCSL.Mutex.guarded l L t hb

theorem body_ticket {P Q : Set (Store V)} {body : Process (resource V) (State Nat) Unit}
    (n : Nat) (hb : body.Triple (bank l L) P (fun _ => Q)) :
    body.Triple (bank l L) ((resource V).sep (ticket l t n) P)
      (fun _ => (resource V).sep (ticket l t n) Q) :=
  Proofs.Machine.SQLiteCSL.Mutex.body_ticket l L t n hb

theorem initial {s : State Nat} {P : Set (Store V)} {w : Store V}
    (idle : s.slot l.key = .idle l.kind) (hw : w ∈ (resource V).sep P L)
    (bound : ∀ x ≥ l.base, w x = none) :
    ∃ v, v ∈ (resource V).sep ((resource V).sep (ticket l t 0) P) (bank l L s) :=
  Proofs.Machine.SQLiteCSL.Mutex.initial l L t idle hw bound

theorem handler_step {S A : Type} {vis : Silmaril.Machine.MemInterface.V2.Sail.Mutex.Visibility Nat S A}
    {a b : Joint S Nat A} {op : Op} {r e} (k : Nat)
    (dom : op = .enter (some k) ∨ op = .leave (some k))
    (h : extra (.locking true) vis t op r e a b) (w : Store V) :
    (call V t op).step false a.2.1 w true b.2.1 w :=
  Proofs.Machine.SQLiteCSL.Mutex.handler_step t k dom h w

theorem protocol_step {s u : State Nat} {w w' : Store V} {op : Op}
    (h : (call V t op).step false s w true u w')
    (c : Silmaril.SSA.MemoryDialects.Control) (live : (c.thread t).live) :
    ∃ r d, step (.locking true) true s t op = .done r d ∧ u = d.apply ∧
      match Dialect.lifecycle d with
      | none => Dialect.control c u = Dialect.control c s
      | some act => (Dialect.control c s).step t act = .ok (Dialect.control c u) :=
  Proofs.Machine.SQLiteCSL.Mutex.protocol_step t h c live

theorem owner {n : Nat} {s : State Nat} {P F : Set (Store V)} {w : Store V}
    (hw : w ∈ (resource V).sep ((resource V).sep ((resource V).sep (ticket l t (n+1)) P) F)
      (bank l L s)) : s.slot l.key = .held l.kind t n :=
  Proofs.Machine.SQLiteCSL.Mutex.owner l L t hw

/-- At positive depth no second copy of the invariant is transferred. -/
theorem nested (recursive : l.kind = .dynamic true) (n : Nat) {P Q : Set (Store V)}
    {body : Process (resource V) (State Nat) Unit}
    (hb : body.Triple (bank l L) ((resource V).sep (ticket l t (n+2)) P)
      (fun _ => (resource V).sep (ticket l t (n+2)) Q)) :
    (critical l t body).Triple (bank l L) ((resource V).sep (ticket l t (n+1)) P)
      (fun _ => (resource V).sep (ticket l t (n+1)) Q) :=
  (reenter l L t recursive n P).seq (hb.seq (unwind l L t recursive n Q))

open Silmaril.SSA.SQLiteCSL

/-- The successful path of sqlite3_status64 with actual Sail enter/leave calls. -/
theorem query (lock : Lock Word) (b : Silmaril.SSA.SQLiteCSL.Status) (r : Request) (out : Fields)
    (J : Word → Word → Prop) (hw : r.writable out)
    (reset : r.reset = true → ∀ n p, J n p → J n n) :
    (critical lock t (b.body r)).Triple (bank lock (b.protected J))
      (heap.sep (ticket lock t 0) (object out))
      (fun _ => heap.sep (ticket lock t 0) (r.reported out J)) :=
  guarded lock _ t (body_ticket lock _ t 1 (protected_body b J r out hw reset))

/-- A caller that already owns a recursive mutex keeps exactly one copy of the state. -/
theorem nested_query (lock : Lock Word) (recursive : lock.kind = .dynamic true)
    (b : Silmaril.SSA.SQLiteCSL.Status) (r : Request) (out : Fields)
    (J : Word → Word → Prop) (hw : r.writable out)
    (reset : r.reset = true → ∀ n p, J n p → J n n) :
    (critical lock t (critical lock t (b.body r))).Triple (bank lock (b.protected J))
      (heap.sep (ticket lock t 0) (object out))
      (fun _ => heap.sep (ticket lock t 0) (r.reported out J)) :=
  guarded lock _ t (nested lock _ t recursive 0
    (body_ticket lock _ t 2 (protected_body b J r out hw reset)))

end Silmaril.Machine.SQLiteCSL.Mutex
