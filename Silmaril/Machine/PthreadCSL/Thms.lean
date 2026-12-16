module

public import Silmaril.Machine.PthreadCSL.Defs
import Silmaril.Proofs.Machine.PthreadCSL.Thms

/-! # Framed transfers, blocking and result-dependent postconditions -/

public section

namespace Silmaril.Machine.PthreadCSL

open MemInterface.V2.Sail
open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation (Resource)

variable {T S V : Type} [DecidableEq T] {vis : Mutex.Visibility T S V}
  {R : Resource} {k : Nat} {t : T} {s u : Shared T S V}
  {L P Q : Set R.carrier} {r : Request} {x : Status}

theorem blocked (busy : s.2.owner k ≠ none) :
    ¬ Mutex.extra vis t (.lock k) () (t, .lock k) s u :=
  Proofs.blocked busy

theorem checked_wait (busy : s.2.owner k ≠ none) (other : s.2.owner k ≠ some t) :
    ¬ Reply vis t k .lockChecked s x u :=
  Proofs.checked_wait busy other

theorem error_preserves (h : Reply vis t k r s x u) (err : x ≠ .ok) :
    u = s ∧ after R L r x = before R L r :=
  Proofs.error_preserves h err

/-- The exact same complete resources are admitted on both sides, for every frame. -/
theorem exchange (h : Reply vis t k r s x u) (F : Set R.carrier) :
    R.sep (R.sep (before R L r) F) (bank R k L s) =
      R.sep (R.sep (after R L r x) F) (bank R k L u) :=
  Proofs.exchange h F

theorem checked_triple :
    (checked vis R t k r).Triple (bank R k L) (before R L r) (after R L r) :=
  Proofs.checked_triple

theorem lock_triple :
    (call vis R t (.lock k)).Triple (bank R k L) {R.unit} (fun _ => L) :=
  Proofs.lock_triple

theorem unlock_triple :
    (call vis R t (.unlock k)).Triple (bank R k L) L (fun _ => {R.unit}) :=
  Proofs.unlock_triple

/-- No exclusivity premise is needed for this partial triple. Invalid unlock
has no transition, and every successful unlock checks the issuer. -/
theorem critical_triple {body : Process R (Shared T S V) Unit}
    (h : body.Triple (bank R k L) (R.sep L P) (fun _ => R.sep L Q)) :
    (critical vis R t k body).Triple (bank R k L) P (fun _ => Q) :=
  Proofs.critical_triple h

end Silmaril.Machine.PthreadCSL
