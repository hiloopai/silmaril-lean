module

/-! Linux syscall signatures at the register boundary. The C spellings refer to
kernel entry declarations. A field is one register operand, including each
half of an explicitly split argument. -/

@[expose] public section

namespace Silmaril.X86.ABI.Linux

inductive Entry where
  | syscall | int80
  deriving DecidableEq, Repr, BEq

inductive Mode where
  | native | i386 | x32
  deriving DecidableEq, Repr, BEq

def Mode.entry : Mode → Entry
  | .native | .x32 => .syscall
  | .i386 => .int80

def Mode.regBits : Mode → Nat
  | .i386 => 32
  | .native | .x32 => 64

/-- User pointers embedded in records such as iovec. -/
def Mode.pointerBytes : Mode → Nat
  | .native => 8
  | .i386 | .x32 => 4

def x32Bit : Nat := 0x40000000

def Mode.tag : Mode → Nat
  | .x32 => x32Bit
  | _ => 0

def Entry.mode (entry : Entry) (eax : BitVec 32) : Mode :=
  match entry with
  | .int80 => .i386
  | .syscall => if eax.getLsbD 30 then .x32 else .native

/-- Width and interpretation after the kernel wrapper's parameter cast. -/
inductive Wire where
  | unused | u16 | u32 | s32 | ulong | slong | pointer | pointer32
  deriving DecidableEq, Repr, BEq

def Wire.bits (w : Wire) (m : Mode) : Nat :=
  match w with
  | .unused => 0
  | .u16 => 16
  | .u32 | .s32 | .pointer32 => 32
  | .ulong | .slong | .pointer => m.regBits

def Wire.signed : Wire → Bool
  | .s32 | .slong => true
  | _ => false

def Wire.isPointer : Wire → Bool
  | .pointer | .pointer32 => true
  | _ => false

structure Field where
  name : String
  cType : String
  wire : Wire
  deriving DecidableEq, Repr

inductive Availability where
  /-- Named vector. Configuration and permissions are external. -/
  | vector
  /-- Allocated row without an entry symbol. -/
  | reserved
  /-- Explicit or permanently unimplemented entry point. -/
  | stub
  deriving DecidableEq, Repr, BEq

inductive Flow where
  | ordinary | exits | replacesImage | restoresContext
  deriving DecidableEq, Repr, BEq

/-- Semantic hints for successful results. All retain the entire kernel word. -/
inductive ResultKind where
  | kernelLong | address | count | descriptor | processId | offset
  deriving DecidableEq, Repr

structure Prototype where
  symbol : String
  source : String
  fields : List Field
  deriving DecidableEq, Repr

structure Signature where
  mode : Mode
  number : Nat
  name : String
  availability : Availability
  prototype : Prototype
  flow : Flow
  result : ResultKind
  deriving DecidableEq, Repr

def Signature.eax (s : Signature) : BitVec 32 :=
  BitVec.ofNat 32 (s.mode.tag + s.number)

abbrev Slot := Fin 6

def Signature.field (s : Signature) (i : Slot) : Field :=
  s.prototype.fields[i.val]?.getD ⟨"", "", .unused⟩

def Signature.slot? (s : Signature) (label : String) : Option Slot :=
  (List.finRange 6).find? fun i =>
    (s.field i).wire != .unused && (s.field i).name == label

def Signature.width (s : Signature) (i : Slot) : Nat :=
  (s.field i).wire.bits s.mode

/-- Each component has exactly the bit width of its own named operand.
Unused slots have the unique zero-width value. -/
structure Arguments (s : Signature) where
  get : (i : Slot) → BitVec (s.width i)

/-- Statically checked field projection by the name in the C declaration.
For dynamically supplied names, inspect `Signature.slot?` instead. -/
def Arguments.named {s : Signature} (a : Arguments s) (label : String)
    (present : (s.slot? label).isSome := by decide) :
    BitVec (s.width ((s.slot? label).get present)) :=
  a.get ((s.slot? label).get present)

def Arguments.nat {s : Signature} (a : Arguments s) (i : Slot) : Nat :=
  (a.get i).toNat

def Arguments.integer {s : Signature} (a : Arguments s) (i : Slot) : Int :=
  if (s.field i).wire.signed then (a.get i).toInt else (a.nat i : Int)

/-- One-based Linux error number. -/
abbrev Errno := {k : Nat // 1 ≤ k ∧ k ≤ 4095}

def Errno.raw (k : Errno) (m : Mode) : BitVec m.regBits :=
  BitVec.ofInt m.regBits (-(k.val : Int))

/-- Conventional error decoding, including address results. The raw word
alone cannot distinguish a negative F_GETOWN owner from an errno. -/
def errno? {n : Nat} (w : BitVec n) : Option Nat :=
  if -4095 ≤ w.toInt ∧ w.toInt < 0 then some (-w.toInt).toNat else none

def Flow.canResume (flow : Flow) (error : Bool) : Bool :=
  match flow with
  | .ordinary => true
  | .replacesImage => error
  | .exits | .restoresContext => false

/-- A result at the original continuation. No such value exists for exit. -/
structure ReturnValue (s : Signature) where
  raw : BitVec s.mode.regBits
  resumes : s.flow.canResume (errno? raw).isSome = true
  deriving DecidableEq

/-- Unsigned bits outside the conventional errno interval. This is a
register classification, without evidence of the kernel's actual outcome. -/
def ReturnValue.success? {s : Signature} (r : ReturnValue s) : Option Nat :=
  if (errno? r.raw).isSome then none else some r.raw.toNat

/-- The signed register view, including negative successful words outside
the reserved error interval. -/
def ReturnValue.signed {s : Signature} (r : ReturnValue s) : Int := r.raw.toInt

/-- Interpretations of the word, without choosing an outcome in the
overlapping F_GETOWN range. The process group ID and errno have the
same positive magnitude. -/
inductive ResultReading (bits : Nat) where
  | value (raw : BitVec bits)
  | errnoCandidate (number : Nat)
  | processGroupOrErrno (number : Nat)
  deriving Repr, DecidableEq

def ReturnValue.reading {s : Signature} (r : ReturnValue s) (a : Arguments s) :
    ResultReading s.mode.regBits :=
  match errno? r.raw with
  | none => .value r.raw
  | some n =>
    if (s.name == "fcntl" || s.name == "fcntl64") && a.nat 1 == 9 then .processGroupOrErrno n
    else .errnoCandidate n

/-- A successful exec or sigreturn transfers control. -/
inductive Completion (s : Signature) where
  | resumed (value : ReturnValue s)
  | exited (h : s.flow = .exits)
  | replaced (h : s.flow = .replacesImage)
  | restored (h : s.flow = .restoresContext)

end Silmaril.X86.ABI.Linux
