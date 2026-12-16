module

public import Silmaril.SSA.AssertionIdeas.Thms
import Silmaril.Proofs.SSA.AssertionIdeas.Guards

/-! # Guarding initial and final heaps (§§4.3 and 6.4) -/

public section
namespace Silmaril.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset
open Silmaril.SSA.AssertionPowerset.Ghost Silmaril.Relational.UB

universe u
variable {H X Y : Type u} {c d : Beh H X} {P : Set H} {Q : Post H X}

theorem guard_iff : guard P c = guard P d ↔ Set.EqOn c d P :=
  Proofs.SSA.AssertionIdeas.guard_iff

/-- One typing suffices. Omitting it would equate two faults. -/
theorem equation_iff_guard :
    Equation P c d Q ↔ P ⊆ raw c Q ∧ guard P c = guard P d :=
  Proofs.SSA.AssertionIdeas.equation_iff_guard

theorem guard_inter (P F : Set H) (c : Beh H X) :
    guard P (guard F c) = guard (P ∩ F) c :=
  Proofs.SSA.AssertionIdeas.guard_inter P F c

theorem guard_union {ι : Type*} (A : ι → Set H) :
    guard (⋃ i, A i) c = guard (⋃ i, A i) d ↔ ∀ i, guard (A i) c = guard (A i) d :=
  Proofs.SSA.AssertionIdeas.guard_union A

theorem guard_post (hc : P ⊆ raw c Q) (k : X → Beh H Y) :
    guard P (seq c k) = guard P (seq c fun x => guard (Q x) (k x)) :=
  Proofs.SSA.AssertionIdeas.guard_post hc k

/-- A post guard alone cannot exclude a catastrophic fault. -/
theorem typing_iff_guard :
    P ⊆ raw c Q ↔ (∀ h ∈ P, c h ≠ ⊤) ∧ guard P c = guard P (restrictExits Q c) :=
  Proofs.SSA.AssertionIdeas.typing_iff_guard

/-- Guard the error exit by false *after* converting the final fault. -/
theorem typing_iff_report :
    P ⊆ raw c Q ↔ guard P (report c) = guard P (restrictExits (success Q) (report c)) :=
  Proofs.SSA.AssertionIdeas.typing_iff_report

theorem fault_passes_guard (h : H) (Q : Post H X) :
    guard {h} ⊤ = guard {h} (restrictExits Q ⊤) ∧ ¬ Equation {h} ⊤ ⊤ Q :=
  Proofs.SSA.AssertionIdeas.fault_passes_guard h Q

/-- An assume followed by a return is local exactly for predicates
closed under taking subheaps. -/
theorem local_guard_iff [_root_.SSA.SepAlg H] (P : Set H) (x : X) :
    Local (guard P (ret x)) ↔ ∀ h g w, _root_.SSA.SepAlg.Join h g w → w ∈ P → h ∈ P :=
  Proofs.SSA.AssertionIdeas.local_guard_iff P x

end Silmaril.SSA.AssertionIdeas
