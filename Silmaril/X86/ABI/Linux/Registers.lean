module

public import Silmaril.X86.ABI.Linux.Catalogue
public import Silmaril.X86.Basic
public import Silmaril.Machine.Abi.Linux.Mmap.Defs
public import Silmaril.Process.TypedSyscall.Defs

/-! Register packets and Linux EAX dispatch. State updates below construct
representatives for the codec. They do not step the syscall instruction. -/

@[expose] public section

namespace Silmaril.X86.ABI.Linux

def Mode.limit : Mode → Nat
  | .native => Native.limit
  | .i386 => I386.limit
  | .x32 => X32.limit

/-- Untagged index, including named but unimplemented entries. -/
def lookup (m : Mode) (nr : Nat) : Option Signature :=
  let block := match m with
    | .native => Native.block
    | .i386 => I386.block
    | .x32 => X32.block
  if nr ≥ m.limit then none else ((block (nr / 16))[nr % 16]?).join

def catalogue (m : Mode) : List Signature :=
  (List.range m.limit).filterMap (lookup m)

def select (entry : Entry) (eax : BitVec 32) : Option Signature :=
  let mode := entry.mode eax
  (lookup mode (eax.toNat - mode.tag)).filter fun s =>
    decide (s.mode = mode ∧ s.eax = eax)

def Entry.reg (entry : Entry) (i : Slot) : Reg :=
  match entry, i.val with
  | .syscall, 0 => .rdi
  | .syscall, 1 => .rsi
  | .syscall, 2 => .rdx
  | .syscall, 3 => .r10
  | .syscall, 4 => .r8
  | .syscall, _ => .r9
  | .int80, 0 => .rbx
  | .int80, 1 => .rcx
  | .int80, 2 => .rdx
  | .int80, 3 => .rsi
  | .int80, 4 => .rdi
  | .int80, _ => .rbp

def Entry.slot? (entry : Entry) (r : Reg) : Option Slot :=
  (List.finRange 6).find? fun i => entry.reg i == r

/-- Instruction clobbers in addition to the result. Special control transfers
and effects on the saved user context lie outside this ordinary register list. -/
def Entry.clobbers : Entry → List Reg
  | .syscall => [.rcx, .r11]
  | .int80 => []

/-- Each pair denotes the low n bits. -/
def Signature.inputs (s : Signature) : List (Reg × Nat) :=
  (.rax, 32) :: (List.finRange 6).filterMap fun i =>
    if s.width i = 0 then none else some (s.mode.entry.reg i, s.width i)

def Mode.outputs (m : Mode) : List (Reg × Nat) :=
  (.rax, m.regBits) :: m.entry.clobbers.map (fun r => (r, 64))

def Signature.outputs (s : Signature) : List (Reg × Nat) :=
  if s.flow.canResume true then s.mode.outputs else []

structure RawEntry where
  rax : Word
  slots : Slot → Word

def RawEntry.eax (raw : RawEntry) : BitVec 32 := raw.rax.setWidth 32

def observe (entry : Entry) (state : State) : RawEntry :=
  ⟨state.read .rax, fun i => state.read (entry.reg i)⟩

/-- Overlay all seven packet registers, preserving the rest of the state. -/
def install (entry : Entry) (raw : RawEntry) (state : State) : State :=
  { state with regs := fun r =>
      if r = .rax then raw.rax
      else ((entry.slot? r).map raw.slots).getD (state.read r) }

/-- Signature-directed projection. Use dispatch to check the selector. -/
def decode (s : Signature) (raw : RawEntry) : Arguments s :=
  ⟨fun i => (raw.slots i).setWidth (s.width i)⟩

def encode {s : Signature} (a : Arguments s) : RawEntry :=
  ⟨s.eax.setWidth 64, fun i => (a.get i).setWidth 64⟩

def canonical (s : Signature) (raw : RawEntry) : RawEntry :=
  encode (decode s raw)

def decodeReturn (s : Signature) (rax : Word) : Option (ReturnValue s) :=
  let w := rax.setWidth s.mode.regBits
  if h : s.flow.canResume (errno? w).isSome then some ⟨w, h⟩ else none

def encodeReturn {s : Signature} (r : ReturnValue s) : Word := r.raw.setWidth 64

/-- Reuse the opt-in Linux option decoder, preserving its residual bits. -/
def mmapFlags (a : Arguments Native.mmap) : Machine.Abi.Linux.Mmap.Flags :=
  Machine.Abi.Linux.Mmap.decode ((encode a).slots 3)

/-- Existential request. Unknown selectors retain the original RAX and all
six operands, including bits that a recognized prototype might discard. -/
inductive Call (F : Signature → Type) where
  | known (sig : Signature) (value : F sig)
  | unknown (entry : Entry) (raw : RawEntry)

/-- For an unknown selector retain the full conventional operand window. -/
def Call.inputs {F : Signature → Type} : Call F → List (Reg × Nat)
  | .known s _ => s.inputs
  | .unknown e raw => (.rax, 32) :: (List.finRange 6).map fun i =>
      (e.reg i, (e.mode raw.eax).regBits)

def Call.outputs {F : Signature → Type} : Call F → List (Reg × Nat)
  | .known s _ => s.outputs
  | .unknown e raw => (e.mode raw.eax).outputs

def dispatch (entry : Entry) (raw : RawEntry) : Call Arguments :=
  match select entry raw.eax with
  | some s => .known s (decode s raw)
  | none => .unknown entry raw

def Call.map {F G : Signature → Type} (f : (s : Signature) → F s → G s) :
    Call F → Call G
  | .known s a => .known s (f s a)
  | .unknown e raw => .unknown e raw

def Call.packet : Call Arguments → Entry × RawEntry
  | .known s a => (s.mode.entry, encode a)
  | .unknown e raw => (e, raw)

/-- Fill the process library's dependent request/reply interface. The reply
to an unknown call is uninterpreted. -/
def registers : Process.TypedSyscall.Signature where
  Request := Call Arguments
  Response
    | .known s _ => ReturnValue s
    | .unknown .. => Word

end Silmaril.X86.ABI.Linux
