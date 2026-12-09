module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.MemoryAssertions.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds

open Silmaril.Logic.Smt GuardBinding Semantics

structure Entry where
  setupSlot : Nat
  installedSlot : Nat
  term : SE

structure Capture where
  bytes : Nat
  bits : Nat
  before : Nat
  count : Nat
  installed : Nat
  min : Entry
  max : Entry

/-- The type tag identifies actual `ImplFunctions` map lookups at `Signed Int_`.
The stage is the solver's setup snapshot, not a memory or `BindLet` list. -/
def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 4096 then none else
    let some [.list [.atom "target-bounds-v1",
      .list [.atom "stage", .atom "impl-functions-after-solver-add-before-binary-expon"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "target", .atom "signed-int", bytes, bits, .atom "twos-complement"],
      .list [.atom "queue", before, count, installed], .list [.atom "min", ml, mi, l],
      .list [.atom "max", hl, hi, h]]] := readForms input.toUTF8.data.toList | none
    return ⟨← natural bytes, ← natural bits, ← natural before, ← natural count, ← natural installed,
      ⟨← natural ml, ← natural mi, l⟩, ⟨← natural hl, ← natural hi, h⟩⟩

def queueMatches (b : Capture) : Bool :=
  b.bytes == 4 && b.bits == 32 && b.before == 0 && b.count == 60 &&
    b.installed == b.before + b.count && b.min.setupSlot == 2 && b.max.setupSlot == 18 &&
    b.min.installedSlot == b.before + b.min.setupSlot && b.max.installedSlot == b.before + b.max.setupSlot

@[expose] def low : Int := -2147483648
@[expose] def high : Int := 2147483647
@[expose] def lower : SE := eq (Decision.iv Decision.minName) (Decision.lit low)
@[expose] def upper : SE := eq (Decision.iv Decision.maxName) (Decision.lit high)

/-- Only the two selected installed assertions are required here. -/
@[expose] def Holds (b : Capture) (v : Valuation) : Prop :=
  observe v b.min.term = some (.bool true) ∧ observe v b.max.term = some (.bool true)

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}

/-- The two setup terms use the exact nullary signed-int declarations used by
`Decision.Matches` and checked as integer constants in both RF clauses. The
same checked branch supplies the local layout/range observations. -/
structure Linked (s : Dependencies.StaticActivity k d g) (m : MemoryAssertions.Capture) (b : Capture) : Type where
  memory : MemoryAssertions.check s m = true
  queue : queueMatches b = true
  minTerm : b.min.term = lower
  maxTerm : b.max.term = upper
  bytes : k.shape.global.observed.bytes = b.bytes
  minShape : k.shape.global.observed.lo = low
  maxShape : k.shape.global.observed.hi = high

/-- Match name, arity and sort, not only the RHS numerals. `s` already
recognizes the decision clauses; `memory` checks the RF uses. -/
def link (s : Dependencies.StaticActivity k d g) (m : MemoryAssertions.Capture) (b : Capture) :
    Option (Linked s m b) :=
  if h : MemoryAssertions.check s m = true ∧ queueMatches b = true ∧ b.min.term = lower ∧ b.max.term = upper ∧
      k.shape.global.observed.bytes = b.bytes ∧ k.shape.global.observed.lo = low ∧ k.shape.global.observed.hi = high
  then some ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds
