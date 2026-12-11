module

public import Silmaril.Machine.X86.SqliteVarint.Short.Defs
public import Silmaril.X86.SegVC

@[expose] public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)

def getB (p v : Nat) : Codec.Event := ⟨.load, .buffer, p, 1, v⟩
def putB (p v : Nat) : Codec.Event := ⟨.store, .buffer, p, 1, v⟩
def putW (v : Nat) : Codec.Event := ⟨.store, .result, 32, 8, v⟩

def Path (fuel : Nat) (s : State) (m : Memory) (es : List Codec.Event) (n : Word) (u : Memory) : Prop :=
  ∃ fs z, run codecImage 4096 fuel ⟨s, m⟩ = some (fs, z) ∧ z.memory = u ∧
    z.core.rip = 4096 ∧ z.core.read .rsp = 80 ∧ z.core.read .rax = n ∧
    fs.flatMap effects = es.map Access.data ++ [.pop]

variable {s t : State} {m u v : Memory} {fuel len : Nat} {es : List Codec.Event}
  {n : Word} {i : Ext.Instr}

theorem prefixStep {xs : List Codec.Event}
    (hd : instruction codecImage s.rip = some (i, len)) (hr : i ≠ .ret)
    (he : Ext.exec i s m len = .ok t v)
    (ha : effects ⟨⟨s, m⟩, i, len, ⟨t, v⟩⟩ = xs.map Access.data)
    (h : Path fuel t v es n u) : Path (fuel+1) s m (xs ++ es) n u := by
  obtain ⟨fs, z, hf, hm, hi, hp, hax, hacc⟩ := h
  refine ⟨⟨⟨s, m⟩, i, len, ⟨t, v⟩⟩ :: fs, z, ?_, hm, hi, hp, hax, ?_⟩
  · rw [run, hd]; simp only [he, hr, ↓reduceIte, hf, Option.map_some]
  · simp only [List.flatMap_cons, ha, hacc, List.map_append, List.append_assoc]

theorem quiet (hd : instruction codecImage s.rip = some (i, len)) (hr : i ≠ .ret)
    (he : Ext.exec i s m len = .ok t m) (ha : MemEvent.extAccesses i s len = [])
    (h : Path fuel t m es n u) : Path (fuel+1) s m es n u :=
  prefixStep (xs := []) hd hr he (by simp [effects, ha]) h

/-- Continue from the computed post-state of a decoded, non-returning instruction with no accesses. -/
theorem quietNext (hd : instruction codecImage s.rip = some (i, len))
    (k : SegVC.onOk (fun t v => Path fuel t v es n u) (Ext.exec i s m len))
    (hr : i ≠ .ret := by decide) (ha : MemEvent.extAccesses i s len = [] := by rfl) :
    Path (fuel+1) s m es n u := by
  cases he : Ext.exec i s m len <;> rw [he] at k
  case ok t v => exact prefixStep (xs := []) hd hr he (by simp [effects, ha]) k
  all_goals exact False.elim k

def PopOK (m : Memory) := m.readBytes 72 8 = some (Silmaril.Machine.LittleEndian.encodeWords [4096])

theorem ret (hd : instruction codecImage s.rip = some (.ret, 1)) (hp : s.read .rsp = 72)
    (hx : s.read .rax = n) (hl : PopOK m) : Path (fuel+1) s m [] n m := by
  have hpop : popWord s m = some (4096, s.write .rsp 80) := by
    simp [popWord, hp, show m.readBytes 72 8 = _ from hl]
  let t := { s.write .rsp 80 with rip := 4096 }
  refine ⟨[⟨⟨s, m⟩, .ret, 1, ⟨t, m⟩⟩], ⟨t, m⟩, ?_, rfl, rfl, rfl, hx, ?_⟩
  · rw [run, hd]; simp [Ext.exec, hpop, t]
  · simp [effects, MemEvent.extAccesses, MemEvent.popEv, hp, annotate]

def ip (s : State) (p : Word) : State := {s with rip := p}
def addr (r : Reg) (off : BitVec 32 := 0) : Ext.RM := .mem (.ofReg r none off)

end Silmaril.Proofs.Machine.X86.SqliteVarint
