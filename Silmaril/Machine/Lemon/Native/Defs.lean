module

public import Silmaril.Machine.Abi.SystemV.Defs
public import Silmaril.Machine.Link.FnSpec.Defs
public import Silmaril.X86.Str9FsXN.Defs

/-! Native call boundaries for the Lemon compilation contract. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Native

open Silmaril.X86 (Word Byte Reg)
open Silmaril.X86.Sse9 (XState)
open Silmaril.Machine.SystemV.Abi
open Silmaril.Machine.Link
open Silmaril.Process (Memory)

/-- Low canonical Linux user addresses. Null is reserved for C failure results. -/
def userLimit : Nat := 2 ^ 47

def pc (s : XState) : Word := s.m.core.rip
def sp (s : XState) : Nat := (s.m.core.read .rsp).toNat

/-- The integer, string and SSE subset of the public machine. It assumes clear DF,
x87 mode and fixed FP controls. Instructions changing those controls are outside
this execution profile. The FS base comes from the actual machine state. -/
def abiState (s : XState) : Ffi.State where
  machine := s.m
  vectors := fun i => if i < 16 then
    (s.xmm (Silmaril.X86.XReg.ofBitVec (BitVec.ofNat 4 i))).setWidth 512 else 0
  x87 := fun _ => 0
  direction := false
  x87Mode := true
  mxcsr := 0x1f80
  x87Control := 0x037f
  fsBase := s.m.core.fsBase

/-- All arguments here are INTEGER-class register chunks. A chunk of an aggregate
can omit padding, as for the second eightbyte of SQLite's by-value Token. -/
inductive Arg where
  | word (value : Word)
  | int (value : BitVec 32)

def Arg.bytes : Arg → List UInt8
  | .word value => Ffi.bytesOfNat value.toNat 0 8
  | .int value => Ffi.bytesOfNat value.toNat 0 4

def argsAt (s : XState) (args : List Arg) : Prop :=
  args.length ≤ gpArguments.length ∧
  ∀ (i : Nat) (arg : Arg), args[i]? = some arg → ∃ reg, gpArguments[i]? = some reg ∧
    Ffi.locationBytes (abiState s) (.gp reg) arg.bytes.length = some arg.bytes

def resultAt (s : XState) (result : Option Arg) : Prop :=
  ∀ (arg : Arg), arg ∈ result → Ffi.locationBytes (abiState s) (.gp .rax) arg.bytes.length = some arg.bytes

def callAt (s : XState) (exit : Word) (args : List Arg) : Prop :=
  argsAt s args ∧ 0 < exit.toNat ∧ exit.toNat < userLimit ∧
  (sp s + 8) % 16 = 0 ∧ sp s + 8 < userLimit ∧
  s.m.memory.permits .execute exit.toNat = true ∧
  s.m.memory.readBytes (sp s) 8 = some (Silmaril.Machine.LittleEndian.encodeWords [exit])

def returned (s : XState) (exit : Word) (final : XState) : Prop :=
  Ffi.Return ⟨pc s, exit, abiState s, none⟩ (abiState final)

def executable (image : Contract.Image) (address : Nat) : Prop :=
  ∃ byte f, f &&& 4 ≠ 0 ∧ f &&& 1 = 0 ∧ Contract.ContainsF image address byte f

def ImageWellFormed (image : Contract.Image) : Prop :=
  image.Pairwise Silmaril.Formats.ELF.Link.LinkedSection.Disjoint ∧
  ∀ part ∈ image, 0 < part.address ∧ part.address + part.memorySize ≤ userLimit ∧
    part.data.size ≤ part.memorySize ∧ (part.flags = 2 ∨ part.flags = 3 ∨ part.flags = 6)

/-- Immutable loaded code and table bytes. Routes into writable data do not count
as code. Writable linked data and its invariants belong to the action world. -/
def Loaded (image : Contract.Image) (memory : Memory) : Prop :=
  ∀ a b f, FnSpec.ContainsM image a b f → f &&& 1 = 0 →
    0 < a ∧ a < userLimit ∧ memory.bytes.get? a = some b ∧
    memory.permits .read a = true ∧ memory.permits .write a = false ∧
    (f &&& 4 ≠ 0 → memory.permits .execute a = true)

/-- Region permissions are the ones enforced by the public instruction step. -/
def UserMemory (memory : Memory) : Prop :=
  ∀ region ∈ memory.regions, 0 < region.base ∧ region.base + region.size ≤ userLimit

structure Bounds where
  code : Contract.Image
  stackLow : Nat
  stackHigh : Nat
  writes : Nat → Prop

def Bounds.scratch (b : Bounds) (a : Nat) : Prop := b.stackLow ≤ a ∧ a < b.stackHigh

def Bounds.Step (b : Bounds) (s t : XState) : Prop :=
  executable b.code (pc s).toNat ∧ b.stackLow + 128 ≤ sp s ∧ sp s ≤ b.stackHigh ∧
  Silmaril.X86.Str9FsXN.step s = some t ∧
  s.m.memory.WritesWithin t.m.memory (fun a => b.scratch a ∨ b.writes a)

def Bounds.atExit (b : Bounds) (exit : Word) (s : XState) : Prop :=
  pc s = exit ∧ sp s = b.stackHigh + 8

def retInstruction (s : XState) : Prop :=
  Silmaril.X86.Ext8.fetch s.m.memory (pc s).toNat = .inl (.decoded .ret 1)

inductive Transfer where
  | direct | indirect
  deriving DecidableEq

/-- Recognize the transfer from the same decode chain as the instruction step. -/
def callInstruction (s : XState) (kind : Transfer) (exit : Word) : Prop :=
  ∃ length, exit = pc s + BitVec.ofNat 64 length ∧
    match kind with
    | .direct => ∃ rel, Silmaril.X86.Ext8.fetch s.m.memory (pc s).toNat =
        .inl (.decoded (.call rel) length)
    | .indirect => Silmaril.X86.Ext8.fetch s.m.memory (pc s).toNat = .inl .undecodable ∧
        ∃ src, Silmaril.X86.Ext9.fetchNew s.m.memory (pc s).toNat =
          some (some (.callInd src, length))

/-- A watched call consists of actual machine states at the two ABI boundaries. -/
structure Invocation (Hook : Type) where
  hook : Hook
  entry : XState
  final : XState

def Invocation.agrees {Hook : Type} (invocation : Invocation Hook)
    (args : List Arg) (result : Option Arg) : Prop :=
  argsAt invocation.entry args ∧ resultAt invocation.final result

/-- A finite first return. Every instruction, including all callback instructions,
uses the same concrete step. Watched entry addresses can be reached only by the
declared call transfer. The callee must return to the real fallthrough address. -/
inductive Run {Hook : Type} (watch : Word → Option (Hook × Transfer)) :
    Bounds → Word → XState → List (Invocation Hook) → XState → Prop where
  | ret {b : Bounds} {exit : Word} {s t : XState}
      (inside : ¬ b.atExit exit s) (step : b.Step s t) (ret : retInstruction s) (atExit : b.atExit exit t) :
      Run watch b exit s [] t
  | next {b : Bounds} {exit : Word} {s t final : XState} {calls : List (Invocation Hook)}
      (inside : ¬ b.atExit exit s) (step : b.Step s t) (stays : ¬ b.atExit exit t)
      (ordinary : watch (pc t) = none) (rest : Run watch b exit t calls final) :
      Run watch b exit s calls final
  | call {b : Bounds} {exit resume : Word} {s entry after final : XState} {calls : List (Invocation Hook)}
      {hook : Hook} {kind : Transfer}
      (inside : ¬ b.atExit exit s) (step : b.Step s entry) (callee : ¬ b.atExit exit entry)
      (watched : watch (pc entry) = some (hook, kind)) (transfer : callInstruction s kind resume)
      (caller : watch resume = none) (callStack : sp entry + 8 = sp s)
      (abi : callAt entry resume []) (body : Run watch { b with stackHigh := sp entry } resume entry [] after)
      (returnABI : returned entry resume after) (rest : Run watch b exit after calls final) :
      Run watch b exit s (⟨hook, entry, after⟩ :: calls) final

/-- Existence rules out faults and divergence. Universality covers every
admitted first return; each run is a finite execution of the deterministic ISA. -/
def Total {Hook : Type} (b : Bounds) (watch : Word → Option (Hook × Transfer))
    (exit : Word) (s : XState) (post : List (Invocation Hook) → XState → Prop) : Prop :=
  (∃ calls final, Run watch b exit s calls final) ∧
    ∀ calls final, Run watch b exit s calls final → returned s exit final ∧ post calls final

end Silmaril.Machine.Lemon.Native
