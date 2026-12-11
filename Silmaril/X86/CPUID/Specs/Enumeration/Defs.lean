module

public import Silmaril.X86.CPUID.Specs.Range.Defs

/-! Selected Intel enumeration rules (SDM Vol. 1, tables 21-17 and 21-34–36).
These are checks on query availability. They do not constrain raw fallback. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

/-- CPUID reports supported state components, independently of the live
XCR0 and IA32_XSS values. Check the full 64-bit masks. -/
def xstateComponent (main supervisor : CPUIDWords) (n : UInt32) : Bool :=
  (CPUIDWords.join64 main.eax main.edx).toNat.testBit n.toNat ||
  (CPUIDWords.join64 supervisor.ecx supervisor.edx).toNat.testBit n.toNat

namespace QueryPolicy

/-- Extra discovery conditions. For 0DH components, conservatively require
both mask records and use the SDM walk of indices 2 through 62. Other leaves
have no additional conditions here. Always combine this guard with supports. -/
def enumerationGuard (p : QueryPolicy) (c : Oracle) (q : CPUIDQuery) : Bool :=
  if q.leaf = 7 then
    p.supports c ⟨0, 0⟩ && p.supports c ⟨7, 0⟩ && q.subleaf ≤ (c ⟨7, 0⟩).eax
  else if q.leaf = 0xd then
    p.supports c ⟨0, 0⟩ && p.supports c ⟨1, 0⟩ && (c ⟨1, 0⟩).ecx.toNat.testBit 26 &&
      (q.subleaf < 2 || (q.subleaf ≤ 62 && p.supports c ⟨0xd, 0⟩ && p.supports c ⟨0xd, 1⟩ &&
        xstateComponent (c ⟨0xd, 0⟩) (c ⟨0xd, 1⟩) q.subleaf))
  else true

/-- Shared check for pages and feature coordinates. The policy checks the
reported window maximum and admission of the requested subleaf. -/
def enumerated (p : QueryPolicy) (c : Oracle) (q : CPUIDQuery) : Bool :=
  p.supports c q && p.enumerationGuard c q

def checkedRead? (p : QueryPolicy) (c : Oracle) (q : CPUIDQuery) : Option CPUIDWords :=
  if p.enumerated c q then some (c q) else none

def checkedObserve? (p : QueryPolicy) (c : CPUIDImplementation) (q : TypedQuery) :
    Option (TypedResult q) :=
  (p.checkedRead? c.result q.raw).map TypedResult.mk

end QueryPolicy

/-- Optional bundle refinement. A policy may still omit queries.
This condition alone guarantees neither lawful fallback nor legal bit patterns. -/
def EnumerationConsistent (p : QueryPolicy) (c : Oracle) : Prop :=
  ∀ q, p.supports c q → p.enumerationGuard c q

end Silmaril.X86.CPUID.Specs
