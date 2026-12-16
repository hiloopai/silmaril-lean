module

public import Silmaril.Machine.SQLiteCSL.Try.Defs

import Silmaril.Proofs.Machine.SQLiteCSL.Try.Response

public section
namespace Silmaril.Machine.SQLiteCSL.Try

open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation.FirstOrder
open Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
open Silmaril.Machine.SQLiteCSL

variable {V : Type} {p : Handle} {t : Nat} {s : State Nat}

theorem outcome (supported : Bool)
    (safe : ¬ Mutex.bad (step (.locking true) true s t (.enter p))) :
    step (.locking supported) true s t (.attempt p) = .done .busy .keep ∨
      ∃ e, step (.locking supported) true s t (.attempt p) = .done .ok e ∧
        step (.locking true) true s t (.enter p) = .done () e :=
  Proofs.Machine.SQLiteCSL.Try.outcome supported safe

theorem of_enter (supported : Bool) {I : State Nat → Set (Store V)} {P Q : Set (Store V)}
    (enter : (Mutex.call V t (.enter p)).Triple I P (fun _ => Q)) :
    (call V supported p t).Triple I P (response P Q) :=
  Proofs.Machine.SQLiteCSL.Try.of_enter supported enter

theorem handler_step {S A : Type} {vis : Silmaril.Machine.MemInterface.V2.Sail.Mutex.Visibility Nat S A}
    {a b : Joint S Nat A} {r e} (supported : Bool)
    (h : extra (.locking supported) vis t (.attempt p) r e a b) (w : Store V) :
    (call V supported p t).step none a.2.1 w (some r) b.2.1 w :=
  Proofs.Machine.SQLiteCSL.Try.handler_step supported h w

theorem null_attempt (supported : Bool) (I : State Nat → Set (Store V)) (P : Set (Store V)) :
    (call V supported none t).Triple I P (fun r => {v | r = .ok ∧ v ∈ P}) :=
  Proofs.Machine.SQLiteCSL.Try.null_attempt supported I P

theorem first (l : Mutex.Lock V) (L : Set (Store V)) (supported : Bool) :
    (call V supported (some l.key) t).Triple (Mutex.bank l L) (Mutex.ticket l t 0)
      (response (Mutex.ticket l t 0) ((resource V).sep (Mutex.ticket l t 1) L)) :=
  of_enter supported (Mutex.first l L t)

theorem recursive (l : Mutex.Lock V) (L P : Set (Store V)) (h : l.kind = .dynamic true)
    (n : Nat) (supported : Bool) :
    (call V supported (some l.key) t).Triple (Mutex.bank l L)
      ((resource V).sep (Mutex.ticket l t (n+1)) P)
      (response ((resource V).sep (Mutex.ticket l t (n+1)) P)
        ((resource V).sep (Mutex.ticket l t (n+2)) P)) :=
  of_enter supported (Mutex.reenter l L t h n P)

end Silmaril.Machine.SQLiteCSL.Try
