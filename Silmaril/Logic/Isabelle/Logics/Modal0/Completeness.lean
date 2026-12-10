module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Consequence
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Completeness

@[expose] public section

/-! # Strong completeness for global sequent consequence -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

open CategoryTheory
universe u
variable {k : Frame}

theorem proper_expand (m : Model k) : ¬ (unfolded.{u} k).Sat (expand m) (quote ([], [])) :=
  Proofs.Logic.Isabelle.Logics.Modal0.proper_expand m

/-- Every proper Pure model has a pointed Kripke representative, simultaneously
for all object sequents. The frame satisfies the corresponding independent laws. -/
theorem actual_model (N : ProperModel.{u} k) :
    ∃ m : Model k, ∀ s, globalTruth m s ↔ pureTruth N s :=
  Proofs.Logic.Isabelle.Logics.Modal0.actual_model N

/-- The excluded models satisfy every sequent and cannot refute an entailment. -/
theorem improper (N : (unfolded.{u} k).Mod) (h : (unfolded k).Sat N (quote ([], [])))
    (s : Sequent) : (unfolded k).Sat N (quote s) :=
  Proofs.Logic.Isabelle.Logics.Modal0.improper N h s

theorem observations_eq (k : Frame) : kripkeObservations.{u} k = pureObservations.{u} k :=
  Proofs.Logic.Isabelle.Logics.Modal0.observations_eq k

/-- Uses all proper models at the ground signature, modulo agreement on sequents. -/
def observationIso (k : Frame) : kripkeObservations.{u} k ≅ pureObservations.{u} k :=
  eqToIso (observations_eq k)

/-- Unrestricted unfolded entailment on the represented sequents. -/
theorem entails_iff (Γ : Set Sequent) (s : Sequent) :
    (unfolded.{u} k).Entails (quote '' Γ) (quote s) ↔ Entails k Γ s :=
  Proofs.Logic.Isabelle.Logics.Modal0.entails_iff Γ s

/-- Strong completeness, allowing arbitrary sets of global sequent premises. -/
theorem native_iff (Γ : Set Sequent) (s : Sequent) :
    (Ground.nativeER (system (.regular k))).Derives (judgment '' Γ) (judgment s) ↔ Entails k Γ s := by
  erw [Ground.entails_iff.{0} (system (.regular k)) code, Set.image_image]
  exact entails_iff Γ s

theorem pure_iff (Γ : Set Sequent) (s : Sequent) :
    (logic.{0} (axioms (.regular k))).Derives Ground.signature (quote '' Γ) (quote s) ↔
      Entails k Γ s := by
  have h := Ground.derives_set_iff (system (.regular k)) code (judgment '' Γ) (judgment s)
  erw [Set.image_image] at h
  exact h.symm.trans (native_iff Γ s)

/-- Quantification over all pointed frames recovers validity in the existing K institution. -/
theorem pointed_valid (s : Sequent) :
    Entails k ∅ s ↔ ∀ m : Model k, Modal.Sat m.val (translate s) :=
  Proofs.Logic.Isabelle.Logics.Modal0.pointed_valid s

theorem complete (L R : Context) : Derives (.regular k) [] L R ↔
    ∀ m : Model k, Modal.Sat m.val (translate (L, R)) := by
  have e := (pure_iff (k := k) ∅ (L, R)).trans (pointed_valid (L, R))
  erw [Set.image_empty] at e
  exact (Ground.derives_empty_iff (system (.regular k)) code _).trans e

/-- Membership in the semantic closure of the axiom family, at its declaring signature. -/
theorem closure_iff (s : Sequent) :
    quote s ∈ (Institution.AxiomFamily.semanticClosure Pure.inst.{u}
      (axioms (.regular k))).obj Ground.signature ↔
      ∀ m : Model k, Modal.Sat m.val (translate s) :=
  (Ground.mem_semanticClosure (system (.regular k)) code (judgment s)).trans (complete s.1 s.2)

end Silmaril.Logic.Isabelle.Logics.Modal0
