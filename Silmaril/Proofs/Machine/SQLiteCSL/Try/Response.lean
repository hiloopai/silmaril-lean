module

public import Silmaril.Machine.SQLiteCSL.Try.Defs

public section
namespace Silmaril.Proofs.Machine.SQLiteCSL.Try

open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation.FirstOrder
open Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Try

variable {V : Type} {p : Handle} {t : Nat} {s : State Nat}

theorem outcome (supported : Bool)
    (safe : ¬ Mutex.bad (step (.locking true) true s t (.enter p))) :
    step (.locking supported) true s t (.attempt p) = .done .busy .keep ∨
      ∃ e, step (.locking supported) true s t (.attempt p) = .done .ok e ∧
        step (.locking true) true s t (.enter p) = .done () e := by
  cases p with
  | none => exact .inr ⟨.keep, rfl, rfl⟩
  | some k =>
    simp only [step, acquire, Op.Reply] at safe ⊢
    split at safe <;> cases supported <;> simp_all [Mutex.bad] <;> grind

theorem of_enter (supported : Bool) {I : State Nat → Set (Store V)} {P Q : Set (Store V)}
    (enter : (Mutex.call V t (.enter p)).Triple I P (fun _ => Q)) :
    (call V supported p t).Triple I P (response P Q) := by
  let A : Option Status → Set (Store V)
    | none => P
    | some r => response P Q r
  refine ⟨A, le_rfl, ?_, ?_, ?_⟩
  · rintro c r rfl
    exact le_rfl
  · rintro c s w F hw ⟨rfl, bad⟩
    have safe := (Process.atomic_iff.mp enter s F w hw).1
    rcases outcome supported safe with g | ⟨_, g, _⟩ <;> simp [g, Mutex.bad] at bad
  · rintro c s w c' u v F hw ⟨rfl, rfl, r, d, rfl, he, rfl⟩
    obtain ⟨safe, update⟩ := Process.atomic_iff.mp enter s F v hw
    rcases outcome supported safe with g | ⟨e, g, ok⟩
    · cases g.symm.trans he
      exact hw
    · cases g.symm.trans he
      exact update _ _ ⟨rfl, (), _, ok, rfl⟩

theorem handler_step {S A : Type} {vis : Silmaril.Machine.MemInterface.V2.Sail.Mutex.Visibility Nat S A}
    {a b : Joint S Nat A} {r e} (supported : Bool)
    (h : extra (.locking supported) vis t (.attempt p) r e a b) (w : Store V) :
    (call V supported p t).step none a.2.1 w (some r) b.2.1 w := by
  obtain ⟨available, d, hd, _, hu, _⟩ := h
  refine ⟨rfl, rfl, r, d, rfl, ?_, hu⟩
  cases p <;> exact hd

theorem null_attempt (supported : Bool) (I : State Nat → Set (Store V)) (P : Set (Store V)) :
    (call V supported none t).Triple I P (fun r => {v | r = .ok ∧ v ∈ P}) := by
  let A : Option Status → Set (Store V)
    | none => P
    | some r => {v | r = .ok ∧ v ∈ P}
  refine ⟨A, le_rfl, ?_, ?_, ?_⟩
  · rintro c r rfl
    exact le_rfl
  · rintro c s w F hw ⟨_, bad⟩
    exact bad
  · rintro c s w c' u v F hw ⟨rfl, rfl, r, d, rfl, he, rfl⟩
    cases he
    obtain ⟨_, _, j, ⟨_, _, k, hp, hf⟩, hi⟩ := hw
    exact ⟨_, _, j, ⟨_, _, k, ⟨rfl, hp⟩, hf⟩, hi⟩

end Silmaril.Proofs.Machine.SQLiteCSL.Try
