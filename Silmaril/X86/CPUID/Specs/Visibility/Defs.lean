module

public import Silmaril.X86.CPUID.Specs.Features.Defs

/-! MSR-dependent visibility of entire CPUID leaves. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

/-- The filter cannot distinguish subleaves. True permits the usual
range and subleaf checks to decide support. -/
abbrev LeafGate := MSRState → UInt32 → Bool

namespace LeafGate

/-- A positive gate. Members of the group require a known, set MSR bit. -/
def requiresBit (group : UInt32 → Bool) (addr : UInt32) (bit : Fin 64) : LeafGate :=
  fun s l => !group l || s.setBitAt addr bit

def inter (v w : LeafGate) : LeafGate := fun s l => v s l && w s l

def query (v : LeafGate) (s : MSRState) (q : CPUIDQuery) : Bool := v s q.leaf

/-- A view of an existing oracle. Filtering never rewrites the raw replies
or the maximum-leaf probes. -/
def restrict (v : LeafGate) (s : MSRState) (p : QueryPolicy) : QueryPolicy :=
  { p with subleaves := fun l => if v s l then p.subleaves l else .absent }

/-- Bundles for which the original support policy already respects the gate. -/
def respected (v : LeafGate) (p : QueryPolicy) (s : MSRState) : BundleSpec :=
  fun c => ∀ q, p.supports c q → v.query s q

end LeafGate

namespace GoldmontMaxval

def miscEnable : UInt32 := 0x1a0

def limited (s : MSRState) : Bool := s.setBitAt miscEnable 22

/-- Limit CPUID Maxval applies to basic leaves. Extended and software-defined
windows remain subject to their own policies. -/
def gate : LeafGate := fun s l => !limited s || classify l != .basic || l ≤ 2

/-- Check CPUIDMAXVAL_LIM_RMV if 7.1 is advertised. A policy hole where
a probe is needed cannot establish that the control is available. -/
def notRemoved (p : QueryPolicy) (c : Oracle) : Bool :=
  (p.reported c).basic < 7 ||
    (p.supports c ⟨7, 0⟩ && ((c ⟨7, 0⟩).eax == 0 ||
      (p.supports c ⟨7, 1⟩ && !(c ⟨7, 1⟩).ebx.toNat.testBit 3)))

/-- Selected Intel Atom Goldmont identity, display family 06, model 5C.
The mask selects extended model, family and base model, ignoring stepping. -/
def profile (p : QueryPolicy) (c : Oracle) : Bool :=
  p.supports c ⟨0, 0⟩ && p.supports c ⟨1, 0⟩ &&
    VendorTriple.ofWords (c ⟨0, 0⟩) == .genuineIntel &&
    (c ⟨1, 0⟩).eax &&& 0x000f0ff0 == 0x000506c0 && notRemoved p c

/-- Fix an unrestricted snapshot u of a processor implementing this control.
Check applicability there, before the control can hide leaf 7. Require a
known MSR and the corresponding actual leaf-0 EAX in the candidate snapshot.
See Intel SDM rev. 093, vol. 1 §21.1.3 and vol. 4 tables 2-2 and 2-12. -/
structure Matches (p : QueryPolicy) (u : Oracle) (s : MSRState) (c : Oracle) : Prop where
  baseline : profile p u
  above : 2 < (p.reported u).basic
  known : (s miscEnable).isSome
  candidate : profile p c
  signature : (c ⟨1, 0⟩).eax = (u ⟨1, 0⟩).eax
  maximum : (p.reported c).basic = if limited s then 2 else (p.reported u).basic

end GoldmontMaxval
end Silmaril.X86.CPUID.Specs
