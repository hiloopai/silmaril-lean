module

public import Silmaril.X86.ABI.Contract.Defs
public import Silmaril.X86.ABI.SysV.Defs

/-! System V as a client of the shared relational ABI interface. The
before/after states are the native FFI observations over x86 and Process.Memory. -/

@[expose] public section
namespace Silmaril.X86.ABI.SysV.Contract

open Silmaril.Machine.SystemV.Abi (Location)
open Silmaril.Machine.SystemV.Abi.Ffi (Call)

/-- Storage identities. AL aliases RAX and vector slices alias the same
512-bit observation, independently of the active vector calling profile. -/
inductive Cell where
  | gp (reg : Reg)
  | vector (index : Nat)
  | x87 (index : Nat)
  | rip
  deriving DecidableEq, Repr

def width : Cell → Nat
  | .gp _ | .rip => 64
  | .vector i => if i < 32 then 512 else 0
  | .x87 i => if i < 8 then 80 else 0

abbrev Locations := Footprint width
abbrev State := Silmaril.Machine.SystemV.Abi.Ffi.State

def registerSlice (loc : Location) (bytes : Nat) : Option (RegRange width) :=
  match loc with
  | .gp r => RegRange.mk? width (.gp r) 0 (8 * bytes)
  | .vector i off => RegRange.mk? width (.vector i) (8 * off) (8 * bytes)
  | .x87 i => RegRange.mk? width (.x87 i) 0 (8 * bytes)

/-- A failed bound check makes just the affected bank incomplete. -/
def slice (r : Range) : Locations :=
  match r.source with
  | .register loc => ⟨.ofOption (registerSlice loc r.bytes), .empty⟩
  | .memory addr => ⟨.empty, .ofOption (ByteRange.mk? addr r.bytes)⟩

def slices : List Range → Locations
  | [] => .empty
  | r :: rs => (slice r).append (slices rs)

def ofRanges : Except String (List Range) → Locations
  | .error _ => .unknown
  | .ok rs => slices rs

/-- Call metadata available to queries even without a concrete machine.
Both contract relations check the supplied stack pointer against the state. -/
structure Context where
  entry : Word
  exit : Word
  sp : Word
  storage : Option Nat := none
  deriving DecidableEq, Repr

def Context.ofCall (c : Call) : Context :=
  ⟨c.entry, c.exit, c.initial.machine.core.read .rsp, c.resultStorage⟩

def Context.call (k : Context) (initial : State) : Call :=
  ⟨k.entry, k.exit, initial, k.storage⟩

def Context.plan (k : Context) (s : Signature) : Except String Plan :=
  s.plan (k.sp.toNat + sysv64.linkSize)

/-- Policy remains fixed when Contract.Relates existentially hides Context. -/
structure Policy where
  unaliased : Nat → Nat → Prop
  writes : Silmaril.Machine.SystemV.Abi.Ffi.Footprint := unrestrictedWrites

inductive Field (s : Signature) where
  | named (index : Fin s.named.length)
  | extra (index : Fin s.mode.extras.length)
  | result | sret | al | stackPointer | link | instructionPointer
  deriving DecidableEq, Repr

/-- Select the actual typed value by the same index as a field query. -/
def valueAt : (ts : List Ty) → Values ts → (i : Fin ts.length) → (ts.get i).Value
  | [], _, i => Fin.elim0 i
  | _ :: _, vs, ⟨0, _⟩ => vs.1
  | _ :: ts, vs, ⟨i + 1, h⟩ => valueAt ts vs.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩

def dataRole : Ty → Role
  | .pointer => .address
  | _ => .value

/-- Whole-object pointee queries include all nested pointer types. The ABI
leaves their targets unspecified, with no register locations or loads. -/
def target (t : Ty) : Locations :=
  if t.containsPointer then ⟨.empty, .unknown⟩ else .empty

def argument (allocations : List Allocation) (i : Nat) : Locations :=
  match allocations[i]? with
  | some a => ofRanges a.ranges
  | none => .unknown

def parameter (phase : Phase) (t : Ty) (role : Role)
    (allocations : List Allocation) (i : Nat) : Locations :=
  if role = .pointee then target t
  else if phase = .before ∧ role = dataRole t then argument allocations i
  else .empty

/-- Even if the storage address is missing, the hidden register and its
echo are known. An unresolved indirect object affects memory only. -/
def resultData (p : Plan) (storage : Option Nat) : Locations :=
  match p.result with
  | .indirect size _ => ⟨.empty, .ofOption (storage.bind fun addr => ByteRange.mk? addr size)⟩
  | _ => ofRanges (p.resultRanges none)

def hidden (p : Plan) (storage : Option Nat) (phase : Phase) (role : Role) : Locations :=
  match p.result, phase, role with
  | .indirect .., .before, .address => slice ⟨0, 8, .register (.gp .rdi)⟩
  | .indirect .., .after, .address => slices p.echoRanges
  | .indirect .., .after, .pointee => resultData p storage
  | _, _, _ => .empty

/-- Storage slices can include padding. The native value queries additionally
supply object offsets and masks describing the constrained bits. -/
def fieldLocations (s : Signature) (k : Context) (p : Plan)
    (phase : Phase) (field : Field s) (role : Role) : Locations :=
  match field with
  | .named i => parameter phase (s.named.get i) role p.named i.val
  | .extra i => parameter phase (s.mode.extras.get i) role p.extras i.val
  | .result =>
      match phase, s.result with
      | .after, some t =>
          if role = .pointee then target t
          else if role = dataRole t then resultData p k.storage else .empty
      | _, _ => .empty
  | .sret => hidden p k.storage phase role
  | .al =>
      if p.variadic ∧ phase = .before ∧ role = .value then
        slice ⟨0, 1, .register (.gp .rax)⟩ else .empty
  | .stackPointer =>
      if role = .address then slice ⟨0, 8, .register (.gp .rsp)⟩ else .empty
  | .link =>
      if phase = .before ∧ role = .address then slice ⟨0, 8, .memory k.sp.toNat⟩ else .empty
  | .instructionPointer =>
      if role = .address then ⟨.ofOption (RegRange.mk? width .rip 0 64), .empty⟩ else .empty

def direction : Phase → Direction
  | .before => .read
  | .after => .write

def locations (s : Signature) (k : Context) (phase : Phase) (q : Query (Field s)) :
    Locations :=
  if q.direction ≠ direction phase then .empty
  else match k.plan s with
    | .error _ => .unknown
    | .ok p => fieldLocations s k p phase q.field q.role

/-- Query a callee-side fetch independently of the entry/return phases. -/
def vaLocations {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) : Locations :=
  match vaRanges h with | none => ⟨.empty, .unknown⟩ | some rs => slices rs

/-- Use the native relations at both phases. Fixing policy outside the
context prevents existential choice of an arbitrary frame or alias policy. -/
def adapter {I : Type} (signature : I → Signature) (policy : Policy) :
    ABI.Contract I State State width where
  Arguments i := SysV.Arguments (signature i)
  ReturnValue i := SysV.ReturnValue (signature i)
  Context _ := Context
  Field i := Field (signature i)
  pre i initial k args := k.sp = initial.machine.core.read .rsp ∧
    Precondition (signature i) args (k.call initial) policy.unaliased
  post i initial k _ final value := k.sp = initial.machine.core.read .rsp ∧
    Postcondition (signature i) value (k.call initial) final policy.writes
  inputs i k _ q := locations (signature i) k .before q
  outputs i k _ _ q := locations (signature i) k .after q

abbrev Fixed := {s : Signature // s.mode = .fixed}
abbrev Variadic := {s : Signature // s.mode = .variadic s.mode.extras}

def sysv (policy : Policy) := adapter (I := Signature) id policy
def fixed (policy : Policy) := adapter (I := Fixed) Subtype.val policy
def variadic (policy : Policy) := adapter (I := Variadic) Subtype.val policy

end Silmaril.X86.ABI.SysV.Contract
