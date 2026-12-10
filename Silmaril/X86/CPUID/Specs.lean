module

public import Silmaril.X86.CPUID.Codec

/-!
# CPUID specifications and restrictions

Specifications are predicates on complete leaf/subleaf observations.  They are independent of
whether the observation came from a register file, the byte-faithful wire machine, or hardware.
-/

@[expose] public section

namespace Silmaril.X86.CPUID

/-- A predicate describing permitted results for each CPUID query. -/
def CPUIDSpec := CPUIDQuery → CPUIDWords → Prop

namespace CPUIDSpec

def atQuery (leaf subleaf : UInt32) (P : CPUIDWords → Prop) : CPUIDSpec :=
  fun q w => q = ⟨leaf, subleaf⟩ ∧ P w

def restrict (Q : CPUIDQuery → Bool) (P : CPUIDSpec) : CPUIDSpec :=
  fun q w => Q q = true → P q w

def implies (P Q : CPUIDSpec) : Prop := ∀ q w, P q w → Q q w

def satisfied (c : CPUIDImplementation) (P : CPUIDSpec) : Prop :=
  ∀ q, P q (c.result q)

def compatible (c : CPUIDImplementation) (P : CPUIDSpec) : Prop := satisfied c P

instance : LE CPUIDSpec := ⟨implies⟩

theorem le_refl (P : CPUIDSpec) : P ≤ P := fun _ _ h => h

theorem le_trans {P Q R : CPUIDSpec} (hpq : P ≤ Q) (hqr : Q ≤ R) : P ≤ R :=
  fun q w h => hqr q w (hpq q w h)

theorem satisfied_mono {c : CPUIDImplementation} {P Q : CPUIDSpec}
    (hPQ : P ≤ Q) (hP : satisfied c P) : satisfied c Q := by
  change ∀ q w, P q w → Q q w at hPQ
  change ∀ q, P q (c.result q) at hP
  intro q
  exact hPQ q (c.result q) (hP q)

end CPUIDSpec

/-- Architectural range and result-shape obligations for an implementation. -/
structure CPUIDLawful (c : CPUIDImplementation) : Prop where
  /-- EAX=0 reports a nonzero maximum basic leaf. -/
  maximum_basic : 0 < (c.result ⟨0, 0⟩).eax.toNat
  /-- EAX=1 is an available basic leaf whenever leaf zero reports it. -/
  leaf_one_available : 1 ≤ (c.result ⟨0, 0⟩).eax.toNat
  /-- The vendor interpretation preserves the three returned words. -/
  vendor_roundtrip : VendorTriple.toWords (VendorTriple.ofWords (c.result ⟨0, 0⟩)) =
    ⟨0, (c.result ⟨0, 0⟩).ebx, (c.result ⟨0, 0⟩).ecx, (c.result ⟨0, 0⟩).edx⟩

/-- A spec for one feature bit in one returned word. -/
def featureBit (leaf subleaf : UInt32) (get : CPUIDWords → UInt32)
    (bit : Nat) (value : Bool) : CPUIDSpec :=
  CPUIDSpec.atQuery leaf subleaf (fun w => Leaf1.bit (get w) bit = value)

/-- A spec for availability of a leaf according to EAX=0. -/
def leafAvailable (maximum leaf : UInt32) : Prop := leaf.toNat ≤ maximum.toNat

end Silmaril.X86.CPUID
