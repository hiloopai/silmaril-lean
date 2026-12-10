module

public import Silmaril.Logic.Isabelle.Logics.S43.Defs
public import Silmaril.Logic.Isabelle.Logics.Modal0.Thms

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.S43

open CategoryTheory Modal0

universe u

theorem axioms_ne_bot : axioms ≠ ⊥ := Modal0.axioms_ne_bot _

theorem derives_iff (Γ : List Judgment) (j : Judgment) :
    system.derives Γ j ↔ (Isabelle.logic.{0} axioms).Derives Ground.signature
      (sentence '' {p | p ∈ Γ}) (sentence j) :=
  Modal0.derives_iff _ Γ j

def fromNative : Ground.native.{u} system ⟶ inst.{u} := Ground.fromNative system code

noncomputable def fragmentIso : Ground.native.{u} system ≅ Ground.fragment.{u} system code :=
  Modal0.fragmentIso _

/-- The literal rules derive every object sequent without premises. -/
theorem collapse (L R : Context) : system.derives [] (.seq L R) := Modal0.collapse L R

theorem pure_collapse (L R : Context) :
    (Isabelle.logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq L R)) :=
  (Ground.derives_empty_iff system code _).mp (collapse L R)

/-- Every unfolded model accepts the empty sequent. Every nonempty Kripke
model rejects it, so no truth-preserving expansion on these quotations exists. -/
theorem disagrees (N : ((Isabelle.rooms.{u} axioms).obj Ground.signature).Mod) (m : Model .s43) :
    ((Isabelle.rooms.{u} axioms).obj Ground.signature).Sat N (sentence (.seq [] [])) ∧ ¬ sat m (.seq [] []) :=
  ⟨Isabelle.logic_sound.{u} axioms _ _ _ (pure_collapse [] []) N (fun _ h => h.elim),
    fun h => List.not_mem_nil (h m.val.point (by simp)).choose_spec.1⟩

theorem guarded_lt : Guarded.axioms < axioms :=
  lt_of_le_not_ge guarded_le_literal (literal_not_le .s43)

def fromGuarded : Guarded.inst.{u} ⟶ inst.{u} := Isabelle.family.map (homOfLE guarded_le_literal)

namespace Guarded

theorem axioms_ne_bot : axioms ≠ ⊥ := Modal0.axioms_ne_bot _

theorem derives_iff (Γ : List Judgment) (j : Judgment) :
    system.derives Γ j ↔ (Isabelle.logic.{0} axioms).Derives Ground.signature
      (sentence '' {p | p ∈ Γ}) (sentence j) :=
  Modal0.derives_iff _ Γ j

def fromNative : Ground.native.{u} system ⟶ inst.{u} := Ground.fromNative system code

noncomputable def fragmentIso : Ground.native.{u} system ≅ Ground.fragment.{u} system code :=
  Modal0.fragmentIso _

theorem locallySound : system.LocallySound (@sat .s43) := Modal0.locallySound .s43

noncomputable def kripkeIso :
    Ground.concrete.{u} (@sat .s43) ≅ Ground.concreteFragment.{u} code locallySound :=
  Modal0.kripkeIso .s43

/-- Closed sequent proofs are exactly validity in the corresponding pointed models. -/
theorem complete (L R : Context) : system.derives [] (.seq L R) ↔
    ∀ m : Model .s43, Modal.Sat m.val (translate (L, R)) :=
  Modal0.complete L R

/-- Arbitrary global premises at the ground signature. -/
theorem pure_iff (Γ : Set Sequent) (s : Sequent) :
    (Isabelle.logic.{0} axioms).Derives Ground.signature (quote '' Γ) (quote s) ↔
      Entails .s43 Γ s :=
  Modal0.pure_iff Γ s

end Guarded

end Silmaril.Logic.Isabelle.Logics.S43
