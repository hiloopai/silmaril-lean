module

public import Silmaril.X86.ABI.Contract.Thms
public import Silmaril.X86.Spec.Ensures
public import Silmaril.X86.FnContract.Defs
public import Silmaril.Machine.RegisterFragment.Sim.Thms

/-! # Interpreting ABI descriptions in the x86 machine and process models -/

@[expose] public section

namespace Silmaril.X86.ABI

open Silmaril.Process (Memory)

def gprWidth (_ : Reg) : Nat := 64

def RegRange.gpr (r : Reg) : RegRange gprWidth :=
  ⟨r, ⟨0, 64, by simp [gprWidth]⟩⟩

def RegRange.read (s : RegRange gprWidth) (core : State) : BitVec s.bits.size :=
  s.extract core.read

/-- The wrap-aware x86 range vocabulary restricted to a bounded ABI span. -/
def ByteRange.toSpec (s : ByteRange) : Spec.Range := ⟨BitVec.ofNatLT s.base s.valid.1, s.size⟩

def ByteRange.ofSpec? (s : Spec.Range) : Option ByteRange := mk? s.base.toNat s.len

/-- Conservative upper bound for framing. An incomplete list excludes no address. -/
def Ranges.MayCover (s : Ranges ByteRange) (i : Nat) : Prop :=
  s.complete = false ∨ ∃ r ∈ s.known, r.Contains i

/-- The address and extent can be known independently of the decoded payload.
The client supplies a representation relation on bytes, including any endianness. -/
structure MemoryValue (α : Type) where
  range : ByteRange
  value : Option α
  deriving DecidableEq, Repr

namespace MemoryValue

variable {α : Type}

def forget (v : MemoryValue α) : MemoryValue α := { v with value := none }

def Agrees (v : MemoryValue α) (rep : α → List Byte → Prop) (bytes : List Byte) : Prop :=
  ∀ x, v.value = some x → rep x bytes

/-- An accessible, backed entry span. `none` does not require a successful decode. -/
def Read (v : MemoryValue α) (rep : α → List Byte → Prop) (m : Memory) : Prop :=
  ∃ bs, m.readBytes v.range.base v.range.size = some bs ∧ v.Agrees rep bs

/-- Entry write permission and output bytes in the final backing store.
The final mapping need not be readable. This asserts neither a specific write
event nor preservation outside the range. -/
def Written (v : MemoryValue α) (rep : α → List Byte → Prop) (before after : Memory) : Prop :=
  before.Permitted .write v.range.base v.range.size ∧
    ∃ bs, Memory.readBacking after.bytes v.range.base v.range.size = some bs ∧ v.Agrees rep bs

/-- Distinguish an inaccessible or unbacked span from a present value that
the supplied partial decoder cannot interpret. -/
def load? (decode : List Byte → Option α) (m : Memory) (r : ByteRange) :
    Option (MemoryValue α) :=
  (m.readBytes r.base r.size).map fun bs => ⟨r, decode bs⟩

/-- Observe output bytes even on a write-only mapping. -/
def output? (decode : List Byte → Option α) (before after : Memory) (r : ByteRange) :
    Option (MemoryValue α) :=
  if before.Permitted .write r.base r.size then
    (Memory.readBacking after.bytes r.base r.size).map fun bs => ⟨r, decode bs⟩
  else none

end MemoryValue

namespace Contract

variable {I S R : Type} {width : R → Nat}

/-- Keep entry and return machine memories available to a later enrichment. -/
def onMachine (c : Contract I State State width) : Contract I MState MState width :=
  c.comap MState.core MState.core

/-- The underlying nondeterministic transition, with the index as instruction id. -/
def toFrag (c : Contract I S S width) : Silmaril.Machine.RegisterFragment.Frag Set :=
  ⟨I, S, fun i b => {a | c.Step i b a}⟩

/-- Supply a bound on *all* writes separately, including scratch or stack
writes absent from the value queries. No execution or totality proof is implied. -/
def toSpec (c : Contract I S S width) (i : I) (writes : S → Ranges ByteRange) :
    FnContract.Spec S where
  entry s := ∃ k x, c.pre i s k x
  footprint s := (writes s).MayCover
  post := c.Step i

end Contract
end Silmaril.X86.ABI
