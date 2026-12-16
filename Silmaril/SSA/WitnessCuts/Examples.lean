module

public import Silmaril.SSA.WitnessCuts.Example.Defs
import Silmaril.Proofs.SSA.WitnessCuts.Example

/-! # Public tests for cut localization in Neel Krishnaswami's refined SSA -/

public section
namespace SSA.WitnessCuts.Example
open Ref BasePreservation.Escape RecordDerivations

variable (P Q : Assn I [Addr])

/-- Two independent choices of private interface and recursive invariant.
The second comparison expands a stoup β inside the loop. -/
theorem cut : Path structureOfCut exit.wk left.wk right.wk (entry (P.and Q)) :=
  Proofs.cut P Q

/-- The whole middle loop is unavailable in the smaller context. -/
theorem uses_witness : ¬ Omits middle := Proofs.uses_witness

theorem hidden : Proven (.eqLab exit left right (entry (P.and Q)).ex) :=
  Proofs.hidden P Q

/-- The first address serves as witness. The second can be any name. -/
theorem domain (x : ℕ × ℕ) (w : Heap ℕ) :
    w ∈ (entry P).ex.at () x ↔ w ∈ P.sat ((), x.1) :=
  Proofs.domain P x w

example (a b : ℕ) : SepAlg.emp ∈ (entry (Assn.top.and .emp)).ex.at () (a,b) :=
  (domain _ _ _).mpr ⟨trivial, rfl⟩

example : Proven (.eqLab exit left right (entry (Assn.top.and .emp)).ex) :=
  hidden .top .emp

end SSA.WitnessCuts.Example
