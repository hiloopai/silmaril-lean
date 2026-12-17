module

public import Silmaril.SSA.BasePreservation.AllocationCongruence.Thms
public import Silmaril.SSA.HeapTypicality.Observed.Thms

/-! # Replacement with finite observed producers

New proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11 and S2.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapObservationCongruence
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N]

/-- A derivation with the printed heap schemas. Only replacement is
restricted. Its producer must be a finite tree of heap actions, name
generation, functional observations and pure control. The frame,
continuation and other rules are unrestricted. The producer typing in
its original context need not satisfy this recursive proof restriction. -/
inductive Checked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : b ≠ .replace →
      Step (RuleCorrespondence.baseSpecs N) (effects N) X b j →
      (∀ i, X i → Checked i) → Checked j
  | replace (s : Site N) {d n} : Observed.Path s.A d n s.c →
      WithHeap s.produce → Checked s.left → Checked s.right → Checked s.equation

/-- The §4.1 partial endpoint typings and equation, each with the
replacement restriction. Heap schemas require semantic endpoint validity,
so we supply syntactic typings separately. -/
structure Entry {Γ : Ctx sig} {l k : sig.LTy} (L : LTyR (model N) Γ l)
    (t u : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) : Prop where
  left : Checked (.lab .part L t (M.set .none))
  right : Checked (.lab .part L u (M.set .none))
  equation : Checked (.eqLab L t u M)

end SSA.HeapObservationCongruence
