module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Semantics
public import Silmaril.Logic.Isabelle.Logics.Modal0.Presentation
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Soundness

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Modal0

universe u

/-- Global judgment premises, including star and π, are allowed. -/
theorem derives_iff (c : Calculus) (Γ : List Judgment) (j : Judgment) :
    (system c).derives Γ j ↔ (logic.{0} (axioms c)).Derives Ground.signature
      (sentence '' {p | p ∈ Γ}) (sentence j) :=
  Ground.derives_iff (system c) code Γ j

theorem locallySound (k : Frame) : (system (.regular k)).LocallySound (@sat k) :=
  Proofs.Logic.Isabelle.Logics.Modal0.locallySound k

theorem sound {k : Frame} {j : Judgment} (h : Proves (.regular k) j) (m : Model k) : sat m j :=
  Silmaril.Consequence.DerivationSystem.derives_soundFor (locallySound k) _ _ h m (fun _ hj => (List.not_mem_nil hj).elim)

/-- Realize the true judgments of any admissible pointed model in the unfolded institution. -/
noncomputable def expand {k : Frame} (m : Model k) :
    ((rooms.{u} (axioms (.regular k))).obj Ground.signature).Mod :=
  Ground.expand _ code (Ground.theoryOf (locallySound k) m)

theorem sat_expand {k : Frame} (m : Model k) (j : Judgment) :
    ((rooms.{u} (axioms (.regular k))).obj Ground.signature).Sat (expand m) (sentence j) ↔ sat m j :=
  Ground.concrete_iff code (locallySound k) m j

/-- Satisfaction of a quoted sequent in the expansion agrees with native K
semantics throughout the frame, independently of the point. -/
theorem sat_expand_seq {k : Frame} (m : Model k) (L R : Context) :
    ((rooms.{u} (axioms (.regular k))).obj Ground.signature).Sat
      (expand m) (sentence (.seq L R)) ↔
        ∀ v, (Form.lower (S := atoms) (Form.sequent L R)).Holds m.val v :=
  (sat_expand m _).trans (sat_seq m L R)

theorem literal_sound : (system .literal).LocallySound literalSat :=
  Proofs.Logic.Isabelle.Logics.Modal0.literal_sound

/-- The literal calculus also has a distinguishing Pure model. -/
noncomputable def literalModel : ((rooms.{u} (axioms .literal)).obj Ground.signature).Mod :=
  Ground.expand _ code (Ground.theoryOf literal_sound ())

theorem literalModel_rejects :
    ¬ ((rooms.{u} (axioms .literal)).obj Ground.signature).Sat
      literalModel (sentence (.star .left [] [.bot])) :=
  fun h => nomatch (Ground.concrete_iff code literal_sound () _).mp h

open CategoryTheory

/-- Exact on rule-closed judgment theories, including in the literal calculus. -/
noncomputable def fragmentIso (c : Calculus) :
    Ground.native.{u} (system c) ≅ Ground.fragment.{u} (system c) code :=
  Ground.fragmentIso _ code

/-- Exact on realizable Kripke truth sets, with the discrete model category. -/
noncomputable def kripkeIso (k : Frame) :
    Ground.concrete.{u} (@sat k) ≅ Ground.concreteFragment.{u} code (locallySound k) :=
  Ground.concreteIso code (locallySound k)

end Silmaril.Logic.Isabelle.Logics.Modal0
