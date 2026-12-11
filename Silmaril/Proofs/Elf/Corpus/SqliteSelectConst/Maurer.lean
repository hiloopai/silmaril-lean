module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Defs
public import Silmaril.Process.Mt.MaurerPGA.Thms
public import Mathlib.Logic.Relation

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.MaurerPGA (Local Registers)
open Silmaril.Semantics
open Silmaril.X86.MemEvent (Event)

theorem store_frame {p : Layout} {span : Span} {memory out : Memory} {bytes : List Byte}
    (hlen : bytes.length = span.width)
    (write : memory.writeBytes (p.address span.start) bytes = some out) :
    memory.WritesWithin out (fun a => ∃ l ∈ span.footprint, p.address l = a) := by
  apply ((Memory.writesOnly_iff_writesWithin ..).mp (Memory.writeBytes_writesOnly write)).mono
  intro a within
  rw [hlen] at within
  let i : Fin span.width := ⟨a - p.address span.start, by omega⟩
  refine ⟨span.cell i, ⟨i, rfl⟩, ?_⟩
  have address : p.address (span.cell i) = p.address span.start + i.val := by
    simp [MaurerPGA.Placement.address, MaurerPGA.Span.cell, MaurerPGA.Span.start, Nat.add_assoc]
  rw [address]
  dsimp [i]
  omega

theorem local_frame {p : Layout} {localOp : Local size} {regs regs' : Registers}
    {memory memory' : Memory} {reply : Bool} {events : List Event}
    (run : (localOp.effect regs).run p regs memory = some (regs', reply, events, memory')) :
    memory.WritesWithin memory' (fun a => ∃ span value,
      localOp = .store span value ∧ ∃ cell ∈ span.footprint, p.address cell = a) := by
  cases localOp with
  | regs =>
    simp only [Local.effect, MaurerPGA.Plain.run, Option.some.injEq, Prod.mk.injEq] at run
    cases run.2.2.2
    exact .refl _ _
  | load dst span test =>
    cases read : memory.readBytes (p.address span.start) span.width <;>
      simp [Local.effect, MaurerPGA.Plain.run, read] at run
    obtain ⟨_, _, _, rfl⟩ := run
    exact .refl _ _
  | store span value =>
    cases write : memory.writeBytes (p.address span.start) (le span.width (value regs)) <;>
      simp [Local.effect, MaurerPGA.Plain.run, write] at run
    obtain ⟨_, _, _, rfl⟩ := run
    exact (store_frame (by simp [le]) write).mono
      (fun _ h => ⟨span, value, rfl, h⟩)

theorem actions_frame {p : Layout} {body : List Action} {regs regs' : Registers}
    {memory memory' : Memory} (run : runActions p body regs memory = some (regs', memory')) :
    memory.WritesWithin memory' (fun a => ∃ l ∈ writeFootprint body, p.address l = a) := by
  induction body generalizing regs memory with
  | nil =>
    have ⟨_, eq⟩ := Prod.mk.inj (Option.some.inj run)
    cases eq
    exact .refl _ _
  | cons action body ih =>
    cases action with
    | prim => cases run
    | lib => cases run
    | «local» op =>
      cases localRun : (op.effect regs).run p regs memory with
      | none => simp [runActions, localRun] at run
      | some output =>
        obtain ⟨nextRegs, reply, events, middle⟩ := output
        have rest : runActions p body nextRegs middle = some (regs', memory') := by
          simpa [runActions, localRun] using run
        exact ((local_frame localRun).mono
          (fun _ ⟨span, value, eq, cell, mem, addr⟩ =>
            ⟨cell, ⟨span, value, by simp [eq], mem⟩, addr⟩)).trans
          ((ih rest).mono
            (fun _ ⟨cell, ⟨span, value, mem, covered⟩, addr⟩ =>
              ⟨cell, ⟨span, value, List.mem_cons_of_mem _ mem, covered⟩, addr⟩))

theorem pga_fragment {p : Layout} {prog : PGA.Seq Action} {pc t : Nat}
    {body : List Action} {regs regs' : Registers} {memory memory' : Memory}
    (listing : ∀ i (h : i < body.length), prog.at (pc + i) = .basic body[i])
    (run : runActions p body regs memory = some (regs', memory')) :
    Relation.ReflTransGen (virtualStep t) (atPga p prog pc regs, memory)
      (atPga p prog (pc + body.length) regs', memory') := by
  induction body generalizing pc regs memory with
  | nil =>
    cases Option.some.inj run
    simp only [List.length_nil, Nat.add_zero]
    exact .refl
  | cons action rest ih =>
    cases action with
    | prim => cases run
    | lib => cases run
    | «local» op =>
      cases localRun : (op.effect regs).run p regs memory with
      | none => simp [runActions, localRun] at run
      | some output =>
        obtain ⟨nextRegs, reply, events, middle⟩ := output
        have first : prog.at pc = .basic (.local op) := by
          have first := listing 0 (by simp)
          change prog.at (pc + 0) = .basic (.local op) at first
          simpa only [Nat.add_zero] using first
        have step : virtualStep t (atPga p prog pc regs, memory)
            (atPga p prog (pc + 1) nextRegs, middle) := by
          refine ⟨events, ?_⟩
          have hd : MaurerPGA.head (atPga p prog pc regs).cursor =
              .action (.local op) (fun _ => PGA.extractAt prog (pc + 1)) := by
            simp [atPga, PGA.extract_basic prog pc _ first]
          simp only [MaurerPGA.isa, hd, MaurerPGA.actionStep]
          simp only [atPga, localRun, MaurerPGA.State.resume]
        have listed : ∀ i (h : i < rest.length), prog.at (pc + 1 + i) = .basic rest[i] := by
          intro i h
          have entry := listing (i + 1) (by simp; omega)
          change prog.at (pc + (i + 1)) = .basic rest[i] at entry
          simpa [Nat.add_assoc, Nat.add_comm 1] using entry
        have next : runActions p rest nextRegs middle = some (regs', memory') := by
          simpa [runActions, localRun] using run
        simpa [Nat.add_assoc, Nat.add_comm 1] using (ih listed next).head step

theorem pga_run {p : Layout} {call : Call} {regs regs' : Registers} {t : Nat}
    {memory memory' : Memory} (run : runActions p (call.actions p) regs memory = some (regs', memory')) :
    Relation.ReflTransGen (virtualStep t) (atPga p (call.pga p) 0 regs, memory)
      (atPga p (call.pga p) (call.actions p).length regs', memory') := by
  simpa only [Nat.zero_add] using pga_fragment (prog := call.pga p) (pc := 0) (t := t)
    (fun i h => by simp [Call.pga, PGA.Seq.at, List.getElem?_eq_getElem h]) run

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
