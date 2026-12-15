module

public import Silmaril.Machine.MachineIR.External.Defs
import Silmaril.Proofs.Machine.MachineIR.External
import Silmaril.Machine.SQLite.Allocator.Thms

/-! Consequences of accepting a completed external call or a sequence of
calls and local instructions. These results do not identify a dynamic linker
or verify a pthread or libc implementation. -/

public section
namespace Silmaril.Machine.MachineIR.External
open Silmaril.X86 (Word)

theorem admit_spec {resolve : Word → Option Symbol} {handle : Option Word}
    {w v : World} {a b : State} {sym : Symbol} {who : Nat} {event : Event}
    (h : admit resolve handle w a b = some (sym, who, event, v)) :
    returned a b = true ∧ resolve a.cpu.core.rip = some sym ∧ w.actor handle = some who ∧
      observe sym who w a b = some (event, v) :=
  Proofs.Machine.MachineIR.admit_spec h

theorem take_exclusive {m after : Mutex} {who : Nat} {event : Event}
    (h : m.take who = some (event, after)) :
    ∃ depth, after.holder = some (who, depth) ∧
      ∀ other, other ≠ who → after.take other = none ∧ after.give other = none :=
  Proofs.Machine.MachineIR.take_exclusive h

theorem join_completed {w v : World} {who : Nat} {handle : Word} {out : Option Word} {event : Event}
    (h : w.join who handle out = some (event, v)) :
    ∃ c value, w.children handle = some c ∧ c.result = some value ∧ c.name ≠ who ∧
      (out = none ∨ out = some value) ∧ event = .join c.name value ∧ v.children handle = none :=
  Proofs.Machine.MachineIR.join_completed h

theorem failed_resize_preserves {resolve : Word → Option Symbol} {hidden : Nat → Prop}
    {handle : Option Word} {w v : World} {a b : State} {who : Nat} {event : Event}
    (h : Lift resolve hidden handle w a b .realloc who event v)
    (null : b.cpu.core.read .rax = 0) {e : Extent} (live : e ∈ w.heap.live)
    {p : Nat} (inside : inSpan e.addr e.size p) :
    b.memory.bytes.get? p = a.memory.bytes.get? p ∧
      ∀ access, b.memory.permits access p = a.memory.permits access p :=
  Proofs.Machine.MachineIR.failed_resize_preserves h null live inside

theorem segments_sound {code : Code} {resolve : Word → Option Symbol}
    {hidden : State → Nat → Prop} {handle : Option Word}
    {w v : World} {a b : State} {trace : List (Symbol × Nat × Event)}
    (h : Segments (checkedStep code) resolve hidden handle w a trace v b) :
    Segments sourceStep resolve hidden handle w a trace v b :=
  Proofs.Machine.MachineIR.segments_sound h

/-- Grants preserve the abstract histories of unrelated allocations. -/
theorem grant_frame {h : Heap} (g : Grant h) (id : Name)
    (other : id ∉ SQLite.Allocator.writes g.call g.reply) :
    g.after.history.lookupAllocation id = h.history.lookupAllocation id :=
  SQLite.Allocator.lookup_preserved g.step id other

end Silmaril.Machine.MachineIR.External
