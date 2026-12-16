module

public import Silmaril.SSA.MixedSCBounds.Upper.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Upper

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem flat_cas {l : 𝔸} {m n : Logs 𝔸} {r : Trail 𝔸} {w u : Val 𝔸}
    {b : Val 𝔸 ⊕ PUnit.{1}} {B : Finset 𝔸} (e : m.val l = some ⟨r⟩) :
    (flat 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ m B b n ↔
      B = ∅ ∧ (b, n) ∈ compareLog l w u m r :=
  Proofs.SSA.MixedSCBounds.flat_cas e

variable (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
  {V U : RA.View 𝔸} {m n : Mem 𝔸} {B : Finset 𝔸}

/-- A missing address faults even with views. Race faults need
not be visible after projection. No chain premise here. -/
theorem flat_fault (hf : (flat 𝔸).step ⟨k, a⟩ (logs m) = none) :
    (Atomic.mach 𝔸).step ⟨k, (a, V)⟩ m = none :=
  Proofs.SSA.MixedSCBounds.flat_fault k a hf

/-- S2. The RA step keeps its entire reply and binder in SC♭.
Consecutiveness forces every read-modify-write to use the last slot. -/
theorem flat_project (hc : Atomic.Chain m) {b : (Atomic.asig 𝔸).Ret k}
    (hs : (Atomic.mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, U) n) :
    (flat 𝔸).ActStep ⟨k, a⟩ (logs m) B b (logs n) :=
  Proofs.SSA.MixedSCBounds.flat_project k a hc hs

end Silmaril.SSA.MixedSCBounds
