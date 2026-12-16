module

public import Silmaril.Machine.PthreadCSL.Defs

/-! # Framed transfers, blocking and result-dependent postconditions -/

public section

namespace Silmaril.Machine.PthreadCSL.Proofs

open MemInterface.V2.Sail
open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation (Resource)

variable {T S V : Type} [DecidableEq T] {vis : Mutex.Visibility T S V}
  {R : Resource} {k : Nat} {t : T} {s u : Shared T S V}
  {L P Q : Set R.carrier} {r : Request} {x : Status}

theorem blocked (busy : s.2.owner k ≠ none) :
    ¬ Mutex.extra vis t (.lock k) () (t, .lock k) s u := by
  exact fun h => busy ((Mutex.lock_iff ..).mp h.2.1).1

theorem checked_wait (busy : s.2.owner k ≠ none) (other : s.2.owner k ≠ some t) :
    ¬ Reply vis t k .lockChecked s x u := by
  intro h
  cases h with
  | ok h => exact blocked busy h
  | deadlock h => exact other h

theorem error_preserves (h : Reply vis t k r s x u) (err : x ≠ .ok) :
    u = s ∧ after R L r x = before R L r := by
  cases h with
  | ok _ => exact (err rfl).elim
  | busy | deadlock | permission => exact ⟨rfl, rfl⟩

/-- The exact same complete resources are admitted on both sides, for every frame. -/
theorem exchange (h : Reply vis t k r s x u) (F : Set R.carrier) :
    R.sep (R.sep (before R L r) F) (bank R k L s) =
      R.sep (R.sep (after R L r x) F) (bank R k L u) := by
  have rotate : R.sep (R.sep {R.unit} F) L = R.sep (R.sep L F) {R.unit} := by
    rw [R.emp_sep, R.sep_comm (R.sep L F), R.emp_sep, R.sep_comm F]
  cases h with
  | busy | deadlock | permission => rfl
  | ok h =>
    cases r with
    | trylock | lockChecked =>
      obtain ⟨src, dst⟩ := (Mutex.lock_iff ..).mp h.2.1
      unfold bank
      rw [src, dst, Function.update_self]
      exact rotate
    | unlockChecked =>
      obtain ⟨src, dst⟩ := (Mutex.unlock_iff ..).mp h.2.1
      unfold bank
      rw [src, dst, Function.update_self]
      exact rotate.symm

theorem checked_triple :
    (checked vis R t k r).Triple (bank R k L) (before R L r) (after R L r) := by
  refine ⟨fun c => c.elim (before R L r) (after R L r), fun _ h => h, ?_, ?_, ?_⟩
  · rintro c x rfl _ h
    exact h
  · exact fun _ h => h
  · rintro c a w d b v F hw ⟨rfl, rfl, x, rfl, reply⟩
    exact (exchange (L := L) reply F) ▸ hw

theorem lock_triple :
    (call vis R t (.lock k)).Triple (bank R k L) {R.unit} (fun _ => L) := by
  apply Process.atomic_iff.mpr
  intro a F w hw
  refine ⟨id, ?_⟩
  rintro b v ⟨step, rfl⟩
  exact (exchange (L := L) (Reply.ok (r := .trylock) step) F) ▸ hw

theorem unlock_triple :
    (call vis R t (.unlock k)).Triple (bank R k L) L (fun _ => {R.unit}) := by
  apply Process.atomic_iff.mpr
  intro a F w hw
  refine ⟨id, ?_⟩
  rintro b v ⟨step, rfl⟩
  exact (exchange (L := L) (Reply.ok (r := .unlockChecked) step) F) ▸ hw

/-- No exclusivity premise is needed for this partial triple. Invalid unlock
has no transition, and every successful unlock checks the issuer. -/
theorem critical_triple {body : Process R (Shared T S V) Unit}
    (h : body.Triple (bank R k L) (R.sep L P) (fun _ => R.sep L Q)) :
    (critical vis R t k body).Triple (bank R k L) P (fun _ => Q) := by
  have enter := (lock_triple (vis := vis) (t := t) (k := k) (L := L)).frame P
  have leave := (unlock_triple (vis := vis) (t := t) (k := k) (L := L)).frame Q
  rw [R.emp_sep] at enter leave
  exact enter.seq (h.seq leave)

end Silmaril.Machine.PthreadCSL.Proofs
