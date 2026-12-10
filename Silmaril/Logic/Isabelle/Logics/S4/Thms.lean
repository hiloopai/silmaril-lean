module

public import Silmaril.Logic.Isabelle.Logics.S4.Defs
public import Silmaril.Logic.Isabelle.Logics.Modal0.Thms

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.S4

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

theorem locallySound : system.LocallySound (@sat .s4) := Modal0.locallySound .s4

noncomputable def kripkeIso :
    Ground.concrete.{u} (@sat .s4) ≅ Ground.concreteFragment.{u} code locallySound :=
  Modal0.kripkeIso .s4

/-- Closed sequent proofs are exactly validity in the corresponding pointed models. -/
theorem complete (L R : Context) : system.derives [] (.seq L R) ↔
    ∀ m : Model .s4, Modal.Sat m.val (translate (L, R)) :=
  Modal0.complete L R

/-- Arbitrary global premises at the ground signature. -/
theorem pure_iff (Γ : Set Sequent) (s : Sequent) :
    (Isabelle.logic.{0} axioms).Derives Ground.signature (quote '' Γ) (quote s) ↔
      Entails .s4 Γ s :=
  Modal0.pure_iff Γ s

end Silmaril.Logic.Isabelle.Logics.S4
