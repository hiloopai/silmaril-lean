module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Thms
public import Silmaril.SSA.HeapObservationCongruence.Thms

/-! # Weakening with recursive heap producers

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11
and S2. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.HeapWeakening
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence ObservationRelay

variable {N : Type} [DecidableEq N] [Infinite N]

/-- In the full five-action heap table, restrict only replacement.
Check the producer after passing observation witnesses to labels, or
allow any producer whose postcondition forgets the private name.
The finite path test still permits an unchecked *original* producer typing. -/
inductive Checked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : NoReplace b →
      Step (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Checked i) → Checked j
  | replace (s : Site N) : Ready (ProducerTest.code s) (relay true s.c) ∨ Hidden s.Q →
      Checked s.produce → Checked s.left → Checked s.right → Checked s.equation
  | finite (s : Site N) {d n} : HeapTypicality.Observed.Path s.A d n s.c →
      WithHeap s.produce → Checked s.left → Checked s.right → Checked s.equation

/-- Both syntactic endpoint typings and their equation, as required for entry records. -/
structure Entry {Γ : Ctx sig} {l k : sig.LTy} (L : LTyR (model N) Γ l)
    (t u : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) : Prop where
  left : Checked (.lab .part L t (M.set .none))
  right : Checked (.lab .part L u (M.set .none))
  equation : Checked (.eqLab L t u M)

end SSA.HeapWeakening
