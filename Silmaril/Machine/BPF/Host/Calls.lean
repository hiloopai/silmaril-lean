module

public import Silmaril.Machine.BPF.Host.Context

/-! Scalar external calls with an optional explicit first context argument. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Host
open Programs
variable {α : Type}

abbrev Target := Sum ISA.Imm ISA.Extended.KfuncId
abbrev Request := Extended.Request ISA.Imm ISA.Extended.KfuncId Unit

/-- The Linux fd-array index is local to a load. Resolve it even for vmlinux
(index 0). A negative index and the reserved zero BTF ID have no binding. -/
def callee? (objectAt : Nat → Option Nat) : Target → Option Callee
  | .inl imm => some (.helper imm.toNat)
  | .inr id => do
      guard (id.moduleIndex.toInt ≥ 0 && id.btfId != 0)
      let obj ← objectAt id.moduleIndex.toNat
      return .kfunc obj (UInt32.ofBitVec id.btfId)

/-- Only scalar results and scalar arguments following an optional context
pointer are implemented. The Programs handler receives the context implicitly. -/
structure Signature where
  contextFirst : Bool
  scalars : Nat
  deriving DecidableEq, Repr

structure Adapter (α : Type) where
  profile : Profile
  handle : Handler α
  signature : Callee → Option Signature := fun _ => none
  objectAt : Nat → Option Nat := fun _ => none

def arguments? (sig : Signature) (req : Request) : Option (List Value) := do
  let skip := if sig.contextFirst then 1 else 0
  guard (skip + sig.scalars ≤ 5)
  guard (!sig.contextFirst || req.args 0 == some contextPointer)
  ((List.finRange 5).drop skip |>.take sig.scalars).mapM fun i => do
    let w ← req.args i
    return .scalar (UInt64.ofBitVec w)

def resolve? (a : Adapter α) (req : Request) : Option (Callee × List Value) := do
  let c ← callee? a.objectAt req.target
  guard (a.profile.allows c)
  let sig ← a.signature c
  let args ← arguments? sig req
  return (c, args)

/-- Regular returning calls only. The handler can update the shared host state
and any context fields, but must return an encodable layout and a scalar. -/
def reply? (a : Adapter α) (host : State α) (req : Request) : Option (Extended.Reply Unit) := do
  let (c, args) ← resolve? a req
  let (.scalar result, after) ← a.handle c args host | none
  guard (storeOK (layout a.profile) after.ctx)
  return .returned result.toBitVec (install a.profile after.ctx req.world)

def oracle (a : Adapter α) (host : State α) : Extended.Oracle ISA.Imm ISA.Extended.KfuncId Unit :=
  fun req => (reply? a host req).getD (.fail (.rejected .external))

/-- Read the reply from R0 after the VM has applied its calling convention. -/
def callEvents? (a : Adapter α) (target : Target) (s t : VM) : Option (List Event) := do
  let (c, args) ← resolve? a (Extended.request target s)
  let result ← t.regs 0
  return [.call c args (.scalar (UInt64.ofBitVec result))]

def xdp : Adapter (Option UInt32) :=
  { profile := Xdp.profile, handle := Xdp.handle,
    signature := fun c => if c = .helper 23 then some ⟨false, 2⟩ else none }

def socketFilter : Adapter UInt32 :=
  { profile := SocketFilter.profile, handle := SocketFilter.handle,
    signature := fun c => if c = .helper 47 then some ⟨true, 0⟩ else none }

def fentry : Adapter Unit :=
  { profile := Fentry.profile, handle := Fentry.handle,
    signature := fun c => if c = .helper 185 then some ⟨true, 0⟩ else none }

end Silmaril.Machine.BPF.Host
