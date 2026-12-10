module

public import Silmaril.X86.ABI.Contract.Defs
public import Silmaril.X86.ABI.Linux.Defs
public import Silmaril.X86.Machine

/-! Linux syscall observations as indexed ABI contracts. Both variants report
logical operands. Virtual address operations and detailed residuals remain
available in the Linux tree. Nothing here asserts a frame on kernel writes. -/

@[expose] public section

namespace Silmaril.X86.ABI.Linux.Contract

inductive Location where
  | selector
  | operand (slot : Slot)
  | result
  | clobber (reg : Reg)
  deriving DecidableEq, Repr

abbrev width (_ : Reg) : Nat := 64

def lowBits (r : Reg) (n : Nat) : Ranges (RegRange width) :=
  if n = 0 then .empty else .ofOption (RegRange.mk? width r 0 n)

/-- All occupied slots have a value view. Additionally expose declared
pointers and virtual base addresses. Integer-typed command operands can
also carry addresses, so an unclassified address query remains open. -/
def inputRegs (s : Signature) (q : ABI.Query Location) : Ranges (RegRange width) :=
  match q.direction, q.field, q.role with
  | .read, .selector, .value => lowBits .rax 32
  | .read, .operand i, .value => lowBits (s.mode.entry.reg i) (s.width i)
  | .read, .operand i, .address =>
    let base := i == 0 && (s.rules.contains .virtual || s.rules.contains (.mmap false))
    if (s.field i).wire.isPointer || base then lowBits (s.mode.entry.reg i) (s.width i)
    else if s.width i = 0 then .empty else .unknown
  | _, _, _ => .empty

def outputRegs {s : Signature} (r : ReturnValue s) (q : ABI.Query Location) :
    Ranges (RegRange width) :=
  match q.direction, q.field, q.role with
  | .write, .result, .value => lowBits .rax s.mode.regBits
  | .write, .result, .address =>
    if r.success?.isNone then .empty
    else match s.result with
    | .address => lowBits .rax s.mode.regBits
    | .kernelLong => .unknown
    | _ => .empty
  | .write, .clobber reg, .value =>
    if reg ∈ s.mode.entry.clobbers then lowBits reg 64 else .empty
  | _, _, _ => .empty

def areas {m : Mode} (tree : Linux.Footprint m) (i : Slot) (d : ABI.Direction) : List (Area m) :=
  let xs := if d = .read then tree.reads else tree.writes
  xs.filter (·.slot == i)

def byteRanges {m : Mode} : List (Area m) → Ranges ByteRange
  | [] => .empty
  | a :: rest =>
    (Ranges.ofOption (ByteRange.mk? a.span.base a.span.size)).append (byteRanges rest)

/-- Include nested objects in the originating slot's answer. A residual can
affect a different slot, e.g. an unreadable length cell for a socket buffer.
Keep known ranges but conservatively mark every pointee answer incomplete. -/
def userObjects {m : Mode} (tree : Linux.Footprint m) (q : ABI.Query Location) :
    Ranges ByteRange :=
  match q.field, q.role with
  | .operand i, .pointee =>
    let ranges := byteRanges (areas tree i q.direction)
    { ranges with complete := ranges.complete && tree.issues.isEmpty }
  | .result, .pointee =>
    if q.direction = .read then .empty else
      let ranges := byteRanges (tree.writes.filter fun a =>
        match a.layout with
        | .shadowToken _ => true
        | _ => false)
      { ranges with complete := ranges.complete && tree.issues.isEmpty }
  | _, _ => .empty

def selector (e : Entry) (st : State) : Option Signature := select e (observe e st).eax

/-- Entry dispatch and result projection, with memory extents computed from
registers alone. Queries at entry give capacities, including possible writes. -/
def bare : ABI.Contract Signature State State width where
  Arguments := Arguments
  ReturnValue := ReturnValue
  Context _ := Limits
  Field _ := Location
  pre _ st _ a := a.Represents st
  post _ _ _ _ st r := r.Represents st
  inputs s limits a q := ⟨inputRegs s q, userObjects (a.pre .empty limits).objects q⟩
  outputs _ limits a r q :=
    ⟨outputRegs r q, userObjects (a.post r .empty .empty limits).objects q⟩

/-- The pre and post trees must agree with the checked entry snapshot and
entry-writable final backing. Both stages use the same original arguments. -/
def full : ABI.Contract Signature MState MState width where
  Arguments := Precondition
  ReturnValue := Postcondition
  Context _ := Limits
  Field _ := Location
  pre _ st limits p := p.Represents st.core st.memory limits
  post _ st limits p final r := r.Represents p.args final.core st.memory final.memory limits
  inputs s _ p q := ⟨inputRegs s q, userObjects p.objects q⟩
  outputs _ _ _ r q := ⟨outputRegs r.result q, userObjects r.objects q⟩

/-- Union of all modeled output locations, including nested objects.
A disjointness test for just one field cannot exclude the other writes. -/
def logicalWrites {m : Mode} (tree : Linux.Footprint m) : Ranges ByteRange :=
  let all := byteRanges tree.writes
  { all with complete := all.complete && tree.issues.isEmpty }

def writeOverlap {m : Mode} (tree : Linux.Footprint m) (probe : ByteRange) : Option Bool :=
  (logicalWrites tree).test fun r => decide (r.Overlaps probe)

/-- Optional extra hypothesis for clients that can justify a frame.
Requires resolved logical writes, unchanged mappings and preservation
outside the combined write ranges. Neither contract asserts it. -/
def LogicalFrame {m : Mode} (tree : Linux.Footprint m) (before after : Process.Memory) : Prop :=
  (logicalWrites tree).complete = true ∧
    before.WritesWithin after (fun p => ∃ r ∈ (logicalWrites tree).known, r.Contains p)

end Silmaril.X86.ABI.Linux.Contract
