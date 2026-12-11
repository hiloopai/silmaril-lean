module

public import Silmaril.Process.LPS.Isa
public import Silmaril.Semantics.Maurer.Defs
public import Silmaril.Semantics.PGA.Thms

/-! A fixed two-page handle space for a virtual LPS machine. The logical
instruction semantics receives registers and bytes, and the ISA adapter
projects handle addresses into the LPS Sv48 user range. -/

@[expose] public section

namespace Silmaril.Process.LPS.Machines.MaurerPGA

open Silmaril.Semantics
open Silmaril.Elgot.ITree (Tree out vis)

inductive Handle where
  | stack
  | buffer
  deriving DecidableEq

abbrev Offset := Fin 4096
abbrev Addr := Handle × Offset
abbrev Registers := Maurer.State Nat Word
abbrev Memory := Addr → Option Byte

/-- Distinct page indices give disjoint ranges within the LPS user boundary. -/
structure Placement where
  stackPage : Fin (2 ^ 35)
  bufferPage : Fin (2 ^ 35)
  disjoint : stackPage ≠ bufferPage

def Placement.page (p : Placement) : Handle → Fin (2 ^ 35)
  | .stack => p.stackPage
  | .buffer => p.bufferPage

def Placement.base (p : Placement) (h : Handle) : Word := BitVec.ofNat 64 (p.page h * 4096)

def Placement.address (p : Placement) (a : Addr) : Word :=
  BitVec.ofNat 64 (p.page a.1 * 4096 + a.2.val)

/-- Place the stack page at the aligned stack pointer modulo the Sv48
user range. The buffer takes a different page, even at the boundary. -/
def Placement.initial (sp : Word) : Placement :=
  let stack : Fin (2 ^ 35) := ⟨sp.toNat / 4096 % (2 ^ 35), Nat.mod_lt _ (by decide)⟩
  if h : stack = 0 then ⟨stack, 1, h ▸ by decide⟩ else ⟨stack, 0, h⟩

noncomputable def Placement.decode (p : Placement) (w : Word) : Option Addr :=
  open Classical in
  if h : ∃ a, p.address a = w then some (Classical.choose h) else none

inductive Value where
  | reg (r : Nat)
  | imm (value : Word)

def Value.get (regs : Registers) : Value → Word
  | .reg r => regs r
  | .imm value => value

/-- A dynamic offset is read from the register file and checked against its
handle's page size. -/
structure Location where
  handle : Handle
  offset : Value

def Location.resolve (regs : Registers) (loc : Location) : Option Addr :=
  let off := (loc.offset.get regs).toNat
  if h : off < 4096 then some (loc.handle, ⟨off, h⟩) else none

inductive Operand where
  | value (v : Value)
  | addr (address : Addr)

def Operand.get (p : Placement) (regs : Registers) : Operand → Word
  | .value v => v.get regs
  | .addr a => p.address a

structure Trap where
  number : Word
  args : Fin 6 → Operand

inductive Local where
  | regs (op : Maurer.Op Nat Word) (test : Maurer.Test Nat Word)
  | load (register : Nat) (address : Location)
  | store (address : Location) (value : Value)

inductive Action where
  | local (instruction : Local)
  | trap (call : Trap)

abbrev Thread := Tree (PGA.BoolEvent Action) PUnit

/-- Resize the residual thread to the universe required by LPS user states. -/
noncomputable def cursorEquiv : Thread ≃ Shrink.{0} Thread := equivShrink Thread

abbrev Cursor := Shrink.{0} Thread

structure Logical where
  regs : Registers
  bytes : Memory

/-- The only successful memory accesses in the user instruction semantics are
the byte operations below. An absent byte or out-of-handle offset faults. -/
def Local.run (s : Logical) : Local → Option (Logical × Bool × List Addr)
  | .regs op test => some ({ s with regs := op s.regs }, test (op s.regs), [])
  | .load r loc => do
    let a ← loc.resolve s.regs
    let b ← s.bytes a
    return ({ s with regs := Function.update s.regs r (BitVec.ofNat 64 b.toNat) }, true, [a])
  | .store loc value => do
    let a ← loc.resolve s.regs
    let _ ← s.bytes a
    let byte := BitVec.ofNat 8 (value.get s.regs).toNat
    return ({ s with bytes := Function.update s.bytes a (some byte) }, true, [a])

structure Pending where
  call : Trap
  next : Bool → Cursor

structure State where
  placement : Placement
  logical : Logical
  cursor : Cursor
  pending : Option Pending := none

def State.relocate (s : State) (p : Placement) : State := { s with placement := p }

def svcPending (s : State) : Option Word := s.pending.map (·.call.number)

def syscallArgs (s : State) : List Word :=
  match s.pending with
  | none => []
  | some pending =>
    List.ofFn fun i => (pending.call.args i).get s.placement s.logical.regs

noncomputable def actionStep (s : Logical) (a : Action) (next : Bool → Thread) :
    MachineResult (Logical × Cursor × Option Pending × List Addr) :=
  match a with
  | .trap call =>
    .ok (s, cursorEquiv (vis (.action (.trap call)) next), some ⟨call, cursorEquiv ∘ next⟩, [])
  | .local instruction =>
    match instruction.run s with
    | none => .fault
    | some (after, reply, accesses) => .ok (after, cursorEquiv (next reply), none, accesses)

/-- The logical transition is independent of placements. Silent PGA divergence
stutters. A PGA halt without an LPS exit trap faults. -/
noncomputable def logicalStep (s : Logical) (cursor : Cursor) (pending : Option Pending) :
    MachineResult (Logical × Cursor × Option Pending × List Addr) :=
  if pending.isSome then .fault
  else
    let root := out (cursorEquiv.symm cursor)
    open Classical in
    if h : root.Dom then
      match root.get h with
      | .ret _ => .fault
      | .vis (.action a) next => actionStep s a next
    else .ok (s, cursor, none, [])

def projectStep (p : Placement) :
    MachineResult (Logical × Cursor × Option Pending × List Addr) →
      MachineResult (AccessReport State)
  | .fault => .fault
  | .unmodeled => .unmodeled
  | .ok (after, cursor, pending, accesses) =>
    .ok ⟨⟨p, after, cursor, pending⟩, accesses.map fun a => (p.address a, 1)⟩

noncomputable def step (s : State) : MachineResult (AccessReport State) :=
  projectStep s.placement (logicalStep s.logical s.cursor s.pending)

/-- Translate a projected access report. Every address emitted by this ISA
decodes successfully. -/
noncomputable def relocateResult (p q : Placement) :
    MachineResult (AccessReport State) → MachineResult (AccessReport State)
  | .fault => .fault
  | .unmodeled => .unmodeled
  | .ok report => .ok ⟨report.value.relocate q, report.accessed.map fun (w, n) =>
      (((p.decode w).map q.address).getD w, n)⟩

noncomputable def readByte (s : State) (w : Word) : Option Byte :=
  (s.placement.decode w).bind s.logical.bytes

/-- Both prototype pages are read-write where a byte is present. -/
noncomputable def writableByte (s : State) (w : Word) : Option Byte := readByte s w

abbrev Range := Addr × Word

/-- Logical LPS effects. Each range is interpreted within its starting
handle. The copy source is read from the pre-effect snapshot. -/
structure Effect where
  ret : Word
  writes : List (Addr × List Byte) := []
  zeros : List Range := []
  unmaps : List Range := []
  copies : List (Addr × Addr × Word) := []
  copyins : List (Addr × Nat) := []

def Effect.flatten (p : Placement) (e : Effect) : SyscallEffect where
  ret := e.ret
  writes := e.writes.map fun (a, bs) => (p.address a, bs)
  zeros := e.zeros.map fun (a, n) => (p.address a, n)
  unmaps := e.unmaps.map fun (a, n) => (p.address a, n)
  copies := e.copies.map fun (src, dst, n) => ⟨p.address src, p.address dst, n⟩
  copyins := e.copyins.map fun (a, n) => (p.address a, n)

noncomputable def Effect.decode (p : Placement) (e : SyscallEffect) : Effect where
  ret := e.ret
  writes := e.writes.filterMap fun (w, bs) => (p.decode w).map (·, bs)
  zeros := e.zeros.filterMap fun (w, n) => (p.decode w).map (·, n)
  unmaps := e.unmaps.filterMap fun (w, n) => (p.decode w).map (·, n)
  copies := e.copies.filterMap fun c => do
    let src ← p.decode c.src
    let dst ← p.decode c.dst
    return (src, dst, c.len)
  copyins := e.copyins.filterMap fun (w, n) => (p.decode w).map (·, n)

def covers (start : Addr) (count : Nat) (a : Addr) : Bool :=
  a.1 == start.1 && decide (start.2.val ≤ a.2.val ∧ a.2.val < start.2.val + count)

def Effect.apply (e : Effect) (s : Logical) : Logical :=
  let unmapped : Memory := fun a =>
    if e.unmaps.any (fun (start, n) => covers start n.toNat a) then none else s.bytes a
  let zeroed : Memory := fun a =>
    if e.zeros.any (fun (start, n) => covers start n.toNat a) then some 0 else unmapped a
  let copied := e.copies.foldl (fun (mem : Memory) (src, dst, n) a =>
    if covers dst n.toNat a then
      let off := src.2.val + (a.2.val - dst.2.val)
      if h : off < 4096 then s.bytes (src.1, ⟨off, h⟩) else none
    else mem a) zeroed
  let written := e.writes.foldl (fun (mem : Memory) (dst, bs) a =>
    if covers dst bs.length a then bs[a.2.val - dst.2.val]? else mem a) copied
  ⟨Function.update s.regs 0 e.ret, written⟩

/-- The fixed arena admits effects whose starting addresses decode to handles.
Each range ends at its handle boundary. The return register receives the
kernel-supplied word. -/
noncomputable def applyEffect (s : State) (e : SyscallEffect) : State :=
  { s with logical := (Effect.decode s.placement e).apply s.logical }

def advancePastSvc (s : State) : State :=
  match s.pending with
  | none => s
  | some pending =>
    { s with cursor := pending.next (! (s.logical.regs 0).msb), pending := none }

def start (cursor : Cursor) (p : Placement) (bytes : Memory) : State :=
  ⟨p, ⟨fun _ => 0, bytes⟩, cursor, none⟩

/-- The virtual program is supplied by the caller. Its entry point is zero;
the LPS entry block is copied into the stack page at the in-page offset. -/
noncomputable def isa (cursor : Cursor) : UserIsa where
  State := State
  step := fun _ => step
  svcPending := svcPending
  syscallArgs := syscallArgs
  readByte := fun _ => readByte
  writableByte := fun _ => writableByte
  applyEffect := applyEffect
  advancePastSvc := advancePastSvc
  init := fun _ _ sp stack => start cursor (Placement.initial sp) fun a =>
    if a.1 = .stack ∧ sp.toNat % 4096 ≤ a.2.val then stack[a.2.val - sp.toNat % 4096]?
    else some 0
  reportsAccesses := true
  entryFetchable := fun _ pc => pc == 0

/-- Prefix a residual PGA thread with an unconditional register operation. -/
def registerPrefix (op : Maurer.Op Nat Word) (tail : Thread) : Thread :=
  vis (.action (.local (.regs op (fun _ => true)))) (fun _ => tail)

noncomputable def maurerPgaIsa (prog : PGA.Seq Action) : UserIsa :=
  isa (cursorEquiv (PGA.extract prog))

end Silmaril.Process.LPS.Machines.MaurerPGA
