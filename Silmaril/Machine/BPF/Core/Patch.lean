module

public import Silmaril.Machine.BPF.Core.Values
public import Silmaril.Machine.BPF.ISA.Types

/-! # Checked relocation edits on Linux bpf_insn slots -/

@[expose] public section
namespace Silmaril.Machine.BPF.Core

abbrev Slot := ISA.Extended.Raw

/-- libbpf's marker for an unresolvable relocation. No reachability claim. -/
def poisoned : Slot := ⟨0x85, 0, 0, 0, 195896080⟩

structure Edit where
  first : Slot
  second : Option Slot := none
  deriving DecidableEq, Repr

def widthCode : Nat → Option ISA.Byte
  | 1 => some 0x10
  | 2 => some 0x08
  | 4 => some 0
  | 8 => some 0x18
  | _ => none

def wrong (d : Decision) (actual : Nat) : Bool :=
  d.original.validate && actual != d.original.val

/-- The C comparison promotes the signed slot offset to an unsigned 64-bit value. -/
def patchMem (d : Decision) (s : Slot) : Result Edit :=
  if wrong d (s.off.signExtend 64).toNat then .error .wrongOriginal
  else if d.target.val > 32767 then .error .outOfRange
  else if d.unsafeResize then .ok ⟨poisoned, none⟩
  else
    let moved := { s with off := BitVec.ofNat 16 d.target.val }
    if d.original.size == d.target.size then .ok ⟨moved, none⟩
    else if widthCode d.original.size != some (s.code &&& 0x18) then .error .wrongWidth
    else match widthCode d.target.size with
      | none => .error .wrongWidth
      | some w => .ok ⟨{ moved with code := (s.code &&& 0xe7) ||| w }, none⟩

def patchWide (d : Decision) (s t : Slot) : Result Edit :=
  if s.src != 0 || s.off != 0 || t.code != 0 || t.dst != 0 || t.src != 0 || t.off != 0 then
    .error .badInsn
  else if wrong d (t.imm ++ s.imm).toNat then .error .wrongOriginal
  else .ok ⟨{ s with imm := BitVec.ofNat 32 d.target.val },
            some { t with imm := BitVec.ofNat 32 (d.target.val / 2^32) }⟩

/-- Poison overrides original-value and form checks. A wide edit requires two slots. -/
def patch (d : Decision) (s : Slot) (next : Option Slot) : Result Edit :=
  if s.code == 0x18 then
    match next with
    | none => .error .badSite
    | some t =>
      if d.poison then .ok ⟨poisoned, some poisoned⟩ else patchWide d s t
  else if d.poison then .ok ⟨poisoned, none⟩
  else
    let cls := s.code &&& 7
    if cls == 4 || cls == 7 then
      if s.code &&& 8 != 0 then .error .badInsn
      else if wrong d (s.imm.signExtend 64).toNat then .error .wrongOriginal
      else .ok ⟨{ s with imm := BitVec.ofNat 32 d.target.val }, none⟩
    else if cls == 1 || cls == 2 || cls == 3 then patchMem d s
    else .error .badInsn

def Edit.write (e : Edit) (code : List Slot) (i : Nat) : List Slot :=
  let out := code.set i e.first
  match e.second with
  | none => out
  | some t => out.set (i + 1) t

/-- Input offsets are bytes relative to the beginning of the section. -/
def editAt (d : Decision) (code : List Slot) (byteOff : Nat) : Result Edit := do
  if byteOff % 8 != 0 then throw .badSite
  let i := byteOff / 8
  let some s := code[i]? | throw .badSite
  if i > 0 && code[i - 1]?.any (·.code == 0x18) then throw .badSite
  patch d s code[i + 1]?

def patchAt (d : Decision) (code : List Slot) (byteOff : Nat) : Result (List Slot) :=
  (editAt d code byteOff).map (fun e => e.write code (byteOff / 8))

end Silmaril.Machine.BPF.Core
