module

public import Silmaril.SSA.SameBaseConsequence.Comparison
import Silmaril.Proofs.SSA.SameBaseConsequence.Pure

/-! # Agreement for pure value equality on any base -/

public section

namespace Silmaril.SSA.SameBaseConsequence

open CategoryTheory _root_.SSA Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V] {S : Sig}

/-- Reassign the effects on any other background, keeping all pure data.
This also preserves value equality through arbitrary local links. -/
theorem pure_sat_loopModel (I : Categorical V S) (K : IndexedElgotFreyd.{v} V)
    (p : Sentence (direct .pure) S) :
    ((Freyd.pure.categoricalIsos V).room S).Sat (loopModel I K) p ↔
      ((Freyd.pure.categoricalIsos V).room S).Sat I p :=
  Silmaril.Proofs.SSA.SameBaseConsequence.pure_sat_loopModel I K p

/-- Each entire categorical pure value theory is realized by a single
monadic model on the same base. The construction uses thin effects. -/
theorem pure_theory (I : Categorical V S) :
    ∃ M : Monadic V S, ∀ p : Sentence (direct .pure) S,
      ((Freyd.pure.monadicIsos V).room S).Sat M p ↔ ((Freyd.pure.categoricalIsos V).room S).Sat I p :=
  Silmaril.Proofs.SSA.SameBaseConsequence.pure_theory I

/-- Equality before the effect embedding. The signature may contain
effectful instructions, and the premise set may be infinite. -/
theorem pure_entails_iff (Γ : Set (Sentence (direct .pure) S)) (p : Sentence (direct .pure) S) :
    ((Freyd.pure.monadicIsos V).room S).Entails Γ p ↔
      ((Freyd.pure.{v, v, u}.categoricalIsos V).room S).Entails Γ p := by
  refine ⟨fun a I b => ?_, to_monadic⟩
  obtain ⟨M, h⟩ := pure_theory I
  exact (h p).mp (a M (fun q hq => (h q).mpr (b q hq)))

end Silmaril.SSA.SameBaseConsequence
