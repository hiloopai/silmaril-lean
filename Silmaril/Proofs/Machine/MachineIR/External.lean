module

public import Silmaril.Machine.MachineIR.External.Defs
import Silmaril.Machine.MachineIR.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.External
open Silmaril.X86 (Word)

theorem admit_spec {resolve : Word → Option Symbol} {handle : Option Word}
    {w v : World} {a b : State} {sym : Symbol} {who : Nat} {event : Event}
    (h : admit resolve handle w a b = some (sym, who, event, v)) :
    returned a b = true ∧ resolve a.cpu.core.rip = some sym ∧ w.actor handle = some who ∧
      observe sym who w a b = some (event, v) := by
  cases hu : returned a b <;> simp [admit, hu, Option.bind_eq_some_iff] at h
  exact ⟨rfl, h⟩

theorem take_exclusive {m after : Mutex} {who : Nat} {event : Event}
    (h : m.take who = some (event, after)) :
    ∃ depth, after.holder = some (who, depth) ∧
      ∀ other, other ≠ who → after.take other = none ∧ after.give other = none := by
  have owned : ∃ k, after.holder = some (who, k) := by
    unfold Mutex.take at h
    split at h
    · cases h; exact ⟨_, rfl⟩
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
  obtain ⟨k, hk⟩ := owned
  refine ⟨k, hk, fun other ho => ?_⟩
  simp [Mutex.take, Mutex.give, hk, Ne.symm ho]

theorem join_completed {w v : World} {who : Nat} {handle : Word} {out : Option Word} {event : Event}
    (h : w.join who handle out = some (event, v)) :
    ∃ c value, w.children handle = some c ∧ c.result = some value ∧ c.name ≠ who ∧
      (out = none ∨ out = some value) ∧ event = .join c.name value ∧ v.children handle = none := by
  simp [World.join, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, value, hv, ⟨hn, ho⟩, rfl, rfl⟩ := h
  exact ⟨c, value, hc, hv, hn, ho, rfl, by simp⟩

theorem failed_resize_preserves {resolve : Word → Option Symbol} {hidden : Nat → Prop}
    {handle : Option Word} {w v : World} {a b : State} {who : Nat} {event : Event}
    (h : Lift resolve hidden handle w a b .realloc who event v)
    (null : b.cpu.core.read .rax = 0) {e : Extent} (live : e ∈ w.heap.live)
    {p : Nat} (inside : inSpan e.addr e.size p) :
    b.memory.bytes.get? p = a.memory.bytes.get? p ∧
      ∀ access, b.memory.permits access p = a.memory.permits access p := by
  obtain ⟨_, _, _, _, visible, frame⟩ := h
  exact frame p (visible e (List.mem_append_left _ live) p inside) (by simp [writes, null])

theorem segments_sound {code : Code} {resolve : Word → Option Symbol}
    {hidden : State → Nat → Prop} {handle : Option Word}
    {w v : World} {a b : State} {trace : List (Symbol × Nat × Event)}
    (h : Segments (checkedStep code) resolve hidden handle w a trace v b) :
    Segments sourceStep resolve hidden handle w a trace v b := by
  induction h with
  | done => exact .done
  | localRun hr _ ih => exact .localRun (run_sound _ _ _ hr) ih
  | external he _ ih => exact .external he ih

end Silmaril.Proofs.Machine.MachineIR
