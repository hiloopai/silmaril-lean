module

public import Silmaril.Machine.Lemon.Compilation.Defs
public import Silmaril.Machine.CBackend.Lir.Bag.Defs
public import Mathlib.Data.List.Forall2

/-! Parser bags on the closed Lir and native execution models. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation

open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Silmaril.Formats.Lemon.Runtime (Event)
open Silmaril.Machine.Link.Contract (Image Extends)
open Native

namespace IR

def argMatches (arg : Arg) (value : Word) : Prop := arg.matchesWord value

def resultMatches (values : List Word) (result : Option Arg) : Prop :=
  ∀ arg ∈ result, ∃ value, values.head? = some value ∧ argMatches arg value

def byteAt (mem : Lir.Memory) (a : Nat) : Option (BitVec 8) :=
  if a < mem.size then some (mem.bytes a) else none

def storageSpan (owns : Lir.Memory → Span → Prop) (mem : Lir.Memory) (span : Span) : Prop :=
  0 < span.base ∧ span.base + span.size ≤ min userLimit mem.size ∧ owns mem span

def callModel (owns : Lir.Memory → Span → Prop) : Grammar.CallModel (Lir.Receipt Hook) where
  hook := Lir.Receipt.hook
  agrees call args result := List.Forall₂ argMatches args call.args ∧ resultMatches call.values result
  writable call span := storageSpan owns call.after span
  preserved call span := storageSpan owns call.before span ∧
    ∀ a, span.has a → byteAt call.after a = byteAt call.before a
  copied call span base := storageSpan owns call.before span ∧
    storageSpan owns call.after ⟨base.toNat, span.size⟩ ∧
    ∀ i < span.size, byteAt call.after (base.toNat + i) = byteAt call.before (span.base + i)
  -- Locals and the Lir call stack are outside linear memory.
  queryWrites _ call := call.before = call.after

variable {C A K S R T V W O D L : Type}

structure Interface (C A K S R T V W O D : Type) where
  args : Request C A S T D → List Word
  represents : State C A K S V D W → Lir.Memory → Prop
  ready : Request C A S T D → State C A K S V D W → Lir.Memory → Prop
  /-- The representation supplies logical storage rights inside flat Lir memory. -/
  storage : Lir.Memory → Span → Prop
  writes : Request C A S T D → State C A K S V D W → Grammar.Resources → Nat → Prop
  effectsAt : Request C A S T D → Lir.Memory → Lir.Memory → List (Event S R O) → Prop

structure Installation (C A S T D L : Type) where
  link : Lir.Installation L
  watch : Request C A S T D → Lir.FuncId → Option Hook

def BagContract [DecidableEq L] (grammar : Grammar.Spec C A K S R T V W O D)
    (rep : Interface C A K S R T V W O D) (bag : Lir.Bag Method L) (inst : Installation C A S T D L) : Prop :=
  bag.Installed inst.link ∧
  (∀ req, bag.Imports inst.link (inst.watch req)) ∧
  ∀ req state resources mem f,
    bag.entry req.method = some f → rep.represents state mem → rep.ready req state mem →
    bag.MethodContract inst.link (inst.watch req) f (rep.args req) mem fun calls values final =>
      ∃ result events after, Grammar.Outcome grammar (callModel rep.storage) resources state req result calls events after ∧
        resultMatches values result ∧ rep.represents after final ∧ rep.effectsAt req mem final events ∧
        ∀ a, ¬ rep.writes req state resources a → byteAt final a = byteAt mem a

end IR

/-- A bag uses one immutable linked image. Every provider root selects the
code it may execute. Relocations and artifact identity are supplied by the
client's binding predicate (for SQLite, Artifact.Bound). -/
structure AssemblyBag where
  image : Image
  code : Image
  providers : Word → Image

variable {C A K S R T V W O D : Type}

/-- A complete decoded entry instruction in the selected immutable image. -/
def AssemblyBag.DecodedAt (image : Image) (address : Nat) : Prop :=
  ∃ bytes, 0 < bytes.length ∧
    (∀ i byte, bytes[i]? = some byte →
      Silmaril.Machine.Link.Contract.ContainsF image (address + i) byte 6) ∧
    (((Silmaril.X86.Str9FsXN.decode bytes).map Prod.snd = some bytes.length) ∨
      ((Silmaril.X86.Str9FsX.decodeSseL bytes).map Prod.snd = some bytes.length))

structure AssemblyBag.Installed (bag : AssemblyBag) (spec : Spec C A K S R T V W O D) : Prop where
  wellFormed : spec.WellFormed
  image : ImageWellFormed bag.image
  code : Extends bag.code bag.image
  entries : ∀ method address, spec.entries.address method = some address →
    executable bag.code address.toNat ∧ AssemblyBag.DecodedAt bag.code address.toNat
  growth : ∀ growth ∈ spec.growth,
    let hooks := [growth.entries.limit, growth.entries.resize, growth.entries.free]
    hooks.Nodup ∧ ∀ address ∈ hooks, executable bag.image address.toNat
  providers : ∀ req address hook transfer, spec.watch req address = some (hook, transfer) →
    Extends (bag.providers address) bag.image ∧
    ∀ a, executable (bag.providers address) a → ¬ executable bag.code a

/-- A native run with ownership checked at each retirement. Ordinary steps
stay in the bag, while a watched call executes its actual body using the
provider's code image as its instruction-fetch scope. -/
inductive AssemblyBag.Run (bag : AssemblyBag) (watch : Word → Option (Hook × Transfer))
    (b : Bounds) (exit : Word) : XState → Calls → XState → Prop where
  | ret {s t} (owns : executable bag.code (pc s).toNat)
      (inside : ¬ b.atExit exit s) (step : b.Step s t)
      (ret : retInstruction s) (atExit : b.atExit exit t) :
      bag.Run watch b exit s [] t
  | next {s t final calls} (owns : executable bag.code (pc s).toNat)
      (inside : ¬ b.atExit exit s) (step : b.Step s t) (stays : ¬ b.atExit exit t)
      (ordinary : watch (pc t) = none) (rest : bag.Run watch b exit t calls final) :
      bag.Run watch b exit s calls final
  | call {s entry after final calls hook kind resume} (owns : executable bag.code (pc s).toNat)
      (inside : ¬ b.atExit exit s) (step : b.Step s entry) (callee : ¬ b.atExit exit entry)
      (watched : watch (pc entry) = some (hook, kind)) (transfer : callInstruction s kind resume)
      (caller : watch resume = none) (callStack : sp entry + 8 = sp s)
      (abi : callAt entry resume [])
      (body : Native.Run watch { b with code := bag.providers (pc entry), stackHigh := sp entry }
        resume entry [] after)
      (returnABI : returned entry resume after) (rest : bag.Run watch b exit after calls final) :
      bag.Run watch b exit s (⟨hook, entry, after⟩ :: calls) final

/-- The native entry guard is independent of both the IR and its translation. -/
structure AssemblyBag.Admitted (bag : AssemblyBag) (spec : Spec C A K S R T V W O D)
    (req : Request C A S T D) (state : State C A K S V D W) (frame : Frame) (s : XState)
    (exit address : Word) : Prop where
  image : frame.image = bag.image
  entry : spec.entries.address req.method = some address
  pcEntry : pc s = address
  watchEntry : spec.watch req address = none
  watchExit : spec.watch req exit = none
  abi : callAt s exit (spec.args req)
  framed : spec.frameAt req state frame s
  represented : spec.represents state s
  ready : spec.ready req state s

def Spec.outcomeAt (spec : Spec C A K S R T V W O D) (frame : Frame)
    (req : Request C A S T D) (state : State C A K S V D W) (s : XState) (calls : Calls) (final : XState) :
    Prop :=
  ∃ result events after, Outcome spec frame state req result calls events after ∧
    resultAt final result ∧ spec.represents after final ∧ spec.effectsAt req s final events

/-- Total public entries of a co-installed native bag. The actual provider
bodies are part of the finite run. All admitted native returns satisfy the
existing parser lifecycle, even when considered without routing annotations. -/
def AssemblyBag.Contract (bag : AssemblyBag) (spec : Spec C A K S R T V W O D) : Prop :=
  bag.Installed spec ∧
  ∀ req state frame s exit address, bag.Admitted spec req state frame s exit address →
    let b := spec.bounds req state frame s
    (∃ calls final, bag.Run (spec.watch req) b exit s calls final) ∧
    ∀ calls final, Native.Run (spec.watch req) b exit s calls final →
      returned s exit final ∧ spec.outcomeAt frame req state s calls final

end Silmaril.Machine.Lemon.Compilation
