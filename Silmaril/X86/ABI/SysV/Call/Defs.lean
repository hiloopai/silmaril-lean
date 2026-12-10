module

public import Silmaril.X86.ABI.SysV.Plan.Defs
public import Silmaril.Machine.SystemV.Abi.Ffi.Defs

/-! Typed observations at a prototyped call boundary. A reader can be backed
by machine state, a trace, or a callee's register save area. -/

@[expose] public section
namespace Silmaril.X86.ABI.SysV

open Silmaril.Machine.SystemV.Abi

abbrev Reader := Range → Option Nat

def readMemory (s : Ffi.State) (address bytes : Nat) : Option Nat := do
  guard (address + bytes ≤ 2 ^ 64)
  let bs ← s.machine.memory.readBytes address bytes
  return bs.foldr (fun b n => b.toNat + 256 * n) 0

def readState (s : Ffi.State) : Reader := fun r =>
  match r.source with
  | .memory address => readMemory s address r.bytes
  | .register loc => (Ffi.locationBytes s loc r.bytes).map
      (fun bs => bs.foldr (fun b n => b.toNat + 256 * n) 0)

/-- Observe an output in the final backing store with *write* permission.
This is a specification observation, never an architectural load. -/
def observeOutput (s : Ffi.State) : Reader := fun r =>
  match r.source with
  | .memory addr => (s.machine.memory.readWith .write addr r.bytes).map
      (fun bs => bs.foldr (fun b n => b.toNat + 256 * n) 0)
  | .register _ => readState s r

/-- Scatter the slices into their original object positions. The output mask
records coverage, so a missing value bit cannot be silently zero-filled. -/
def gather (read : Reader) : List Range → Option Pattern
  | [] => some ⟨0, 0⟩
  | r :: rest => do
      let n ← read r
      let tail ← gather read rest
      let width := 8 * r.bytes
      return tail.insert (8 * r.offset) (.bits width (n % 2 ^ width))

def Allocation.image (a : Allocation) (read : Reader) : Option Pattern :=
  a.ranges.toOption.bind (gather read)

def Encodes (t : Ty) (v : t.Value) (image : Option Pattern) : Prop :=
  match image with
  | some p => t.shape.Represents v p
  | none => False

def ValuesAt (read : Reader) : (ts : List Ty) → Values ts → List Allocation → Prop
  | [], _, [] => True
  | t :: ts, (v, vs), a :: rest => Encodes t v (a.image read) ∧ ValuesAt read ts vs rest
  | _, _, _ => False

def entrySP (call : Ffi.Call) : Nat := (call.initial.machine.core.read .rsp).toNat

def Signature.atCall (s : Signature) (call : Ffi.Call) : Except String Plan :=
  s.plan (entrySP call + sysv64.linkSize)

/-- In addition to the link and explicit stack arguments, the caller must
account for other names through which the callee could see this storage. -/
def SretAt (p : Plan) (call : Ffi.Call) (unaliased : Nat → Nat → Prop) : Prop :=
  match p.result with
  | .indirect size alignment => ∃ addr, call.resultStorage = some addr ∧
      (call.initial.machine.core.read .rdi).toNat = addr ∧
      addr + size ≤ 2 ^ 64 ∧ addr % alignment = 0 ∧
      call.initial.machine.memory.Permitted .write addr size ∧
      (addr + size ≤ entrySP call ∨ p.base ≤ addr) ∧
      (∀ a ∈ p.named ++ p.extras, ∀ start, a.place = .stack start →
        addr + size ≤ start ∨ start + a.object.size ≤ addr) ∧ unaliased addr size
  | _ => call.resultStorage = none

structure Entry (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) (p : Plan) : Prop where
  planned : s.atCall call = .ok p
  pc : call.initial.machine.core.rip = call.entry
  named : ValuesAt (readState call.initial) s.named args.named p.named
  extras : ValuesAt (readState call.initial) s.mode.extras args.extras p.extras
  alignment : p.base % p.stackAlign = 0
  noWrap : p.base < 2 ^ 64 ∧ p.base + p.stackSize ≤ 2 ^ 64
  link : call.initial.machine.memory.readBytes (entrySP call) 8 =
    some (Silmaril.Machine.LittleEndian.encodeWords [call.exit])
  sret : SretAt p call unaliased
  fs : call.initial.machine.core.fsBase = call.initial.fsBase
  direction : call.initial.direction = false
  x87Mode : call.initial.x87Mode = true
  al : p.allowsAL ((call.initial.machine.core.read .rax).toNat % 256)

def Precondition (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) : Prop :=
  ∃ p, Entry s args call unaliased p

def ResultAt (p : Plan) (call : Ffi.Call) (final : Ffi.State) :
    (t : Option Ty) → ResultType t → Prop
  | none, _ => p.result = .void
  | some t, value =>
      Encodes t value ((p.resultRanges call.resultStorage).toOption.bind
        (gather (observeOutput final))) ∧
      ∀ addr, call.resultStorage = some addr → (final.machine.core.read .rax).toNat = addr

/-- Memory effects of the function body (including stack scratch space)
are supplied separately. Only indirect result storage is implicit. -/
def Plan.resultWrites (p : Plan) (storage : Option Nat) : Ffi.Footprint :=
  match p.result, storage with
  | .indirect size _, some addr => fun x => addr ≤ x ∧ x < addr + size
  | _, _ => fun _ => False

/-- At the ABI boundary alone, body writes (including pointee bytes) are
unspecified. Clients may explicitly narrow this footprint. -/
def unrestrictedWrites : Ffi.Footprint := fun _ => True

def Postcondition (s : Signature) (result : ReturnValue s) (call : Ffi.Call)
    (final : Ffi.State) (writes : Ffi.Footprint := unrestrictedWrites) : Prop :=
  ∃ p, s.atCall call = .ok p ∧ Ffi.Return call final ∧
    final.machine.core.fsBase = final.fsBase ∧ ResultAt p call final s.result result.value ∧
    Ffi.Frame (fun x => writes x ∨ p.resultWrites call.resultStorage x) call final

/-- RSP has its own post-RET equation. Control state is governed by Ffi.Return. -/
def mayClobber : Location → Bool
  | .gp r => r != .rsp && !sysv64.calleeSaved.contains r
  | .vector i _ => i < 32
  | .x87 i => i < 8

def Tags : List Ty → Type
  | [] => Unit
  | t :: ts => t.shape.Tags × Tags ts

def tagsOf : (ts : List Ty) → Values ts → Tags ts
  | [], _ => ()
  | t :: ts, (v, vs) => (t.shape.tagsOf v, tagsOf ts vs)

/-- Read through the same allocation queries as the entry relation. -/
def readValues (read : Reader) : (ts : List Ty) → Tags ts → List Allocation → Option (Values ts)
  | [], _, [] => some ()
  | t :: ts, (tag, tags), a :: rest => do
      let v ← t.shape.decode tag (← a.image read)
      return (v, ← readValues read ts tags rest)
  | _, _, _ => none

def readArguments (s : Signature) (call : Ffi.Call)
    (named : Tags s.named) (extras : Tags s.mode.extras) : Option (Arguments s) := do
  let p ← (s.atCall call).toOption
  let read := readState call.initial
  return ⟨← readValues read s.named named p.named, ← readValues read s.mode.extras extras p.extras⟩

def ResultTags : Option Ty → Type
  | none => Unit
  | some t => t.shape.Tags

def resultTags : (t : Option Ty) → ResultType t → ResultTags t
  | none, _ => ()
  | some t, value => t.shape.tagsOf value

def readResult (p : Plan) (call : Ffi.Call) (final : Ffi.State) :
    (t : Option Ty) → ResultTags t → Option (ResultType t)
  | none, _ => if p.result = .void then some () else none
  | some t, tags => do
      if let some addr := call.resultStorage then
        guard ((final.machine.core.read .rax).toNat = addr)
      let image ← (p.resultRanges call.resultStorage).toOption.bind (gather (observeOutput final))
      t.shape.decode tags image

/-- Decode the return, including the RAX echo. The separate postcondition
also checks preserved registers, control state, control flow and the frame. -/
def readReturn (s : Signature) (call : Ffi.Call) (final : Ffi.State)
    (tags : ResultTags s.result) : Option (ReturnValue s) := do
  let p ← (s.atCall call).toOption
  return ⟨← readResult p call final s.result tags⟩

end Silmaril.X86.ABI.SysV
