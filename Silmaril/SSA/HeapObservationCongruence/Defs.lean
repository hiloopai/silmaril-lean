module

public import Silmaril.SSA.BasePreservation.AllocationCongruence.Thms
public import Silmaril.SSA.HeapTypicality.Observed.Thms

/-! # Replacement with finite observed producers

New proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11 and S2.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapObservationCongruence
open BaseStructure BasePreservation Escape HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N]

/-- A derivation with the printed heap schemas. Only replacement is
restricted. Its producer must be a finite tree of heap actions, name
generation, functional observations and pure control. The frame,
continuation and other rules are unrestricted. -/
inductive Checked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : b ≠ .replace →
      Step (RuleCorrespondence.baseSpecs N) (effects N) X b j →
      (∀ i, X i → Checked i) → Checked j
  | replace (s : Site N) {d n} : Observed.Path s.A d n s.c →
      Checked s.produce → Checked s.left → Checked s.right → Checked s.equation

end SSA.HeapObservationCongruence
