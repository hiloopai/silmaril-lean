module

import Silmaril.Machine.MemInterface.Logged.Regions.X86.Thms

/-! Two code regions sharing the same data byte. One instruction issues two reads. -/

namespace Silmaril.Machine.MemInterface.Logged.Regions.Test

open V2.Free V2.X86 Block Interleaving
open Silmaril.X86.MemoryModel.Tso (Mem writeMem xembed)

structure Local where
  pc : Nat
  first : UInt8
  second : UInt8

inductive Instr where
  | pair | save | probe | overwrite | publish

inductive BlockId where
  | copy | check | writer

inductive RegionId where
  | reader | writer

abbrev Proc := Tree x86Interface Local Local

def read (s : Local) (a : BitVec 64) (next : UInt8 → Proc) : Proc :=
  .request (Byte.read a).val fun
    | .ok r => next (r.bytes 0)
    | .error _ => .ret (.error (.fault s))

def store (s : Local) (a : BitVec 64) (v : UInt8) : Proc :=
  .request (Byte.write a v).val fun
    | .ok _ => .ret (.ok { s with pc := s.pc + 1 })
    | .error _ => .ret (.error (.fault s))

def program : Program x86Interface Local Nat Nat Instr Local where
  pc := Local.pc
  label := id
  advance := Nat.add
  image
    | 0 => some (.pair, 1)
    | 1 => some (.save, 1)
    | 2 => some (.probe, 1)
    | 3 => some (.overwrite, 1)
    | 4 => some (.publish, 1)
    | _ => none
  instr i _ s := match i with
    | .pair => read s 1 fun x => read s 1 fun y => .ret (.ok ⟨s.pc + 1, x, y⟩)
    | .save => store s 2 s.second
    | .probe => read s 3 fun _ => .ret (.ok { s with pc := s.pc + 1 })
    | .overwrite => store s 2 99
    | .publish => store s 1 7

def src : BlockId → Paths.Source Nat Instr
  | .copy => ⟨⟨0, .pair, 1⟩, [⟨1, .save, 1⟩]⟩
  | .check => ⟨⟨2, .probe, 1⟩, [⟨3, .overwrite, 1⟩]⟩
  | .writer => ⟨⟨4, .publish, 1⟩, []⟩

def regions : RegionId → Paths.Region Local Nat BlockId
  | .reader => ⟨(· < 4), fun s => s.pc = 0 ∨ s.pc = 2,
      fun l => if l = 0 then .copy else .check, fun l => 1 - l⟩
  | .writer => ⟨(· = 4), fun s => s.pc = 4, fun _ => .writer, fun _ => 0⟩

def entries : Entries Local Nat BlockId RegionId Bool :=
  ⟨regions, fun t => if t then .reader else .writer, fun t => ⟨if t then 0 else 4, 0, 0⟩⟩

instance (t : Bool) : DecidablePred (entries.region t).support :=
  match t with
  | true => fun l => inferInstanceAs (Decidable (l < 4))
  | false => fun l => inferInstanceAs (Decidable (l = 4))

private theorem read_ok {s a next es t} (h : Branch (read s a next) es (.ok t)) :
    ∃ v rest, Branch (next v) rest (.ok t) := by
  cases h with
  | @reply _ _ r rest _ tail =>
    cases r with
    | error _ => cases tail
    | ok v => exact ⟨v.bytes 0, rest, tail⟩

private theorem store_pc {s a v es t} (h : Branch (store s a v) es (.ok t)) :
    t.pc = s.pc + 1 := by
  cases h with
  | @reply _ _ r _ _ tail => cases r <;> cases tail; rfl

private theorem retire {i n s es t} (h : program.isa.step i n s es (.ok t)) :
    t.pc = s.pc + 1 := by
  cases i with
  | pair =>
    simp only [Program.isa, program] at h
    obtain ⟨_, _, h⟩ := read_ok h
    obtain ⟨_, _, h⟩ := read_ok h
    cases h; rfl
  | probe =>
    simp only [Program.isa, program] at h
    obtain ⟨_, _, h⟩ := read_ok h
    cases h; rfl
  | save | overwrite | publish => exact store_pc h

private theorem reader : program.isa.Wired src (regions .reader) := by
  rintro ⟨n, x, y⟩ (rfl | rfl)
  all_goals
    refine ⟨by simp [regions, program, Program.isa, Paths.ISA.here, src, Paths.Source.code],
      rfl, rfl, Nat.zero_lt_succ 0, ?_⟩
    intro es t step
    have pc := retire step
    rcases t with ⟨m, u, v⟩
    cases pc
    refine ⟨fun _ => rfl, rfl, rfl, Nat.zero_lt_succ 0, ?_⟩
    intro log f edge
    have endPC := retire edge
    rcases f with ⟨j, a, b⟩
    cases endPC
    simp [regions, program, Program.isa, Paths.ISA.here, Paths.ISA.Valid]

private theorem writer : program.isa.Wired src (regions .writer) := by
  rintro ⟨n, x, y⟩ rfl
  refine ⟨by simp [regions, src, Paths.Source.code], rfl, rfl, Nat.zero_lt_succ 0, ?_⟩
  intro es t step
  have pc := retire step
  rcases t with ⟨m, u, v⟩
  cases pc
  simp [regions, program, Program.isa, Paths.ISA.here, Paths.ISA.Valid, src]

private theorem cert : entries.Certified program src 2 := by
  have bound (b : BlockId) : (src b).code.length ≤ 2 := by cases b <;> decide
  rintro (_ | _)
  · exact ⟨rfl, writer, fun _ _ => bound _⟩
  · exact ⟨.inl rfl, reader, fun _ _ => bound _⟩

def grouped := entries.routed program src .unsupported
def flat := entries.dispatch program .stop 2

def heap : Mem
  | 1 | 2 => some 0
  | _ => none

def published := writeMem heap 1 [7]
def saved := writeMem published 2 [7]

def rd (v : UInt8) : Exchange x86Interface :=
  ⟨(Byte.read 1).val, .ok ⟨fun _ => v, fun _ => false⟩⟩

def wr (a : BitVec 64) (v : UInt8) : Exchange x86Interface :=
  ⟨(Byte.write a v).val, .ok ()⟩

def abortRead : Exchange x86Interface := ⟨(Byte.read 3).val, .error ()⟩

def before := [(true, rd 0), (false, wr 1 7)]
def after := [(true, rd 7), (true, wr 2 7), (true, abortRead)]

-- The cut keeps the second read pending, with its first result captured.
def rest := program.dispatch (entries.region true) .stop

def first := Function.update flat true
  (resume (read ⟨0, 0, 0⟩ 1 fun y => .ret (.ok ⟨1, 0, y⟩)) (rest 3))

def middle := Function.update first false (.ret (.ok ⟨5, 0, 0⟩))
def copying := Function.update middle true (rest 3 ⟨1, 0, 7⟩)
def probing := Function.update copying true (rest 2 ⟨2, 0, 7⟩)
def fault : Paths.Outcome Local Local := .error (.fault ⟨2, 0, 7⟩)
def finished := Function.update probing true (.ret fault)

abbrev SC := Step (A := Paths.Outcome Local Local) (Tid := Bool)
  (I := x86Interface) Bridge.scHandler

private theorem flat_prefix : Trace.Runs SC (flat, heap) before (middle, published) := by
  have h₁ := Byte.read_sc true heap 1
  have h₂ := (Byte.write_sc_iff false heap 1 7).2 (by decide)
  exact .cons (Step.reply (ps := flat) (t := true) rfl h₁)
    (.single (Step.reply (ps := first) (t := false) rfl h₂))

private theorem suffix : Trace.Runs SC (middle, published) after (finished, saved) := by
  have h₃ := Byte.read_sc true published 1
  have h₄ := (Byte.write_sc_iff true published 2 7).2 (by decide)
  have h₅ := Byte.read_sc true saved 3
  exact .cons (Step.reply (ps := middle) (t := true) rfl h₃)
    (.cons (Step.reply (ps := copying) (t := true) rfl h₄)
      (.single (Step.reply (ps := probing) (t := true) rfl h₅)))

private theorem grouped_prefix : Trace.Runs SC (grouped, heap) before (middle, published) :=
  (Entries.runs_iff cert SC).mpr flat_prefix

private theorem interleaved : Trace.Runs SC (grouped, heap) (before ++ after) (finished, saved) :=
  grouped_prefix.append suffix

example : finished true = .ret fault ∧ finished false = .ret (.ok ⟨5, 0, 0⟩) ∧
    saved 1 = some 7 ∧ saved 2 = some 7 ∧ saved 3 = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : program.isa.regions src regions .reader ⟨0, 0, 0⟩
    [rd 0, rd 7, wr 2 7, abortRead] fault :=
  Entries.completed_step (t := true) cert interleaved rfl

example : program.isa.regions src regions .writer ⟨4, 0, 0⟩ [wr 1 7] (.ok ⟨5, 0, 0⟩) :=
  Entries.completed_step (t := false) cert grouped_prefix rfl

-- Observe successful byte accesses only. Abort and thread order remain in the full log.
def observe : Bool × Exchange x86Interface → Option Byte.Access
  | (_, ⟨.read 1 0 req, .ok _⟩) => some (.read req.address.toNat)
  | (_, ⟨.write 1 0 req _ _, .ok _⟩) => some (.write req.address.toNat)
  | _ => none

private theorem seen : effects observe (before ++ after) =
    {Byte.Access.read 1, .write 1, .write 2} := by
  change {a | a ∈ [Byte.Access.read 1, .write 1, .read 1, .write 2]} = _
  ext a
  simp [or_left_comm]

example : ∃ es, Trace.Runs SC (flat, heap) es (finished, saved) ∧
    effects observe es = {Byte.Access.read 1, .write 1, .write 2} :=
  (Entries.effects_iff cert SC observe _).mp ⟨_, interleaved, seen⟩

-- The instruction-only budget must account for both instructions in the copy block.
example : ¬entries.Certified program src 1 := by
  intro bad
  have len := (bad true).2.2 _ (bad true).1
  exact Nat.not_succ_le_self 1 len

-- At PC 4 a normal reader exit may transfer to the writer region on the same thread.
def nextRegion (s : Local) : Proc :=
  if s.pc = 4 then program.routed src (entries.region false) .unsupported 1 s
  else .ret (.ok s)

def nextPC (s : Local) : Proc :=
  if s.pc = 4 then program.dispatch (entries.region false) .stop 2 s
  else .ret (.ok s)

example : resume (grouped true) nextRegion = resume (flat true) nextPC := by
  obtain ⟨hs, wire, bound⟩ := cert true
  apply Program.link_eq wire bound hs (Nat.lt_succ_self _) (Nat.le_refl _)
  intro _ s _
  unfold nextRegion nextPC
  split
  · rename_i h
    exact Program.routed_eq (cert false).2.1 (cert false).2.2 h (Nat.zero_lt_succ 0) (by decide)
  · rfl

example : resume (finished true) nextRegion = .ret fault := rfl

-- A route to the wrong block cannot be certified even if its length fits.
example : ¬program.isa.Wired src { regions .reader with route := fun _ => .check } := by
  intro h
  have wrong := (h ⟨0, 0, 0⟩ (.inl rfl)).2.1
  cases wrong

open Silmaril.X86.MemoryModel.Tso (XState enqueue readView XFlush)

def buffered : XState Bool := enqueue (xembed published) true 2 [7]

-- Both threads return while the save is still buffered.
private theorem pending : Trace.Runs X86.Independent (middle, xembed published)
    after (finished, buffered) := by
  have h₃ : X86.issue true (rd 7).1 (xembed published) (rd 7).2 (xembed published) :=
    ⟨rfl, .load _ _ _ _ rfl⟩
  have h₄ : X86.issue true (wr 2 7).1 (xembed published) (wr 2 7).2 buffered :=
    ⟨rfl, rfl, .store _ _ _ _⟩
  have h₅ : X86.issue true abortRead.1 buffered abortRead.2 buffered := ⟨rfl, rfl, rfl⟩
  exact .cons (WithSilent.request (Step.reply (ps := middle) (t := true) rfl h₃))
    (.cons (WithSilent.request (Step.reply (ps := copying) (t := true) rfl h₄))
      (.single (WithSilent.request (Step.reply (ps := probing) (t := true) rfl h₅))))

private theorem delayed : Trace.Runs X86.Independent (grouped, xembed heap)
    (before ++ after) (finished, buffered) :=
  (X86.of_sc grouped_prefix).append pending

example : program.isa.regions src regions .reader ⟨0, 0, 0⟩
    [rd 0, rd 7, wr 2 7, abortRead] fault :=
  Entries.completed (t := true) cert delayed rfl

example : Trace.Runs X86.Weak (flat, xembed heap) (before ++ after) (finished, buffered) :=
  X86.runs_iff.mp ((Entries.runs_iff cert X86.Independent).mp delayed)

example : buffered.memory 2 = some 0 ∧ buffered.buffer true = [(2, [7])] ∧
    readView buffered true 2 1 = some [7] ∧ readView buffered false 2 1 = some [0] :=
  ⟨rfl, rfl, rfl, rfl⟩

example (s' : XState Bool) : ¬X86.issue true (.barrier .mfence) buffered () s' := by
  intro h
  cases h with
  | fence _ empty => cases empty

private theorem drain : XFlush buffered (xembed saved) := by
  have h := XFlush.head buffered true 2 [7] [] rfl
  have clear : Function.update buffered.buffer true [] = fun _ => [] := by
    funext t
    cases t <;> rfl
  rw [clear] at h
  exact h

-- A flush-only suffix changes the heap without adding an exchange or resuming the fault.
example : Trace.Runs X86.Independent (grouped, xembed heap)
    (before ++ after) (finished, xembed saved) := by
  simpa only [List.append_nil] using delayed.append (X86.flushes finished (.single drain))

example : Trace.Runs X86.Independent (grouped, xembed heap)
    (before ++ after) (finished, xembed saved) := X86.of_sc interleaved

end Silmaril.Machine.MemInterface.Logged.Regions.Test
