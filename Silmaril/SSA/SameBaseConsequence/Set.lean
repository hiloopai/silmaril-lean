module

public import Silmaril.SSA.SameBaseConsequence.Pure
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
import Silmaril.Proofs.SSA.SameBaseConsequence.Set

/-! # Agreement for computation equality at pure grade on Set -/

public section

namespace Silmaril.SSA.SameBaseConsequence

open _root_.SSA Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u w

/-- Every non-thin Freyd background on Set distinguishes pure maps.
Otherwise one collision identifies two tags, hence arbitrary case arms. -/
theorem pure_injective_of_not_thin (K : IndexedElgotFreyd.{w} (Type u)) (h : ¬ Thin K) (X Y : Type u) :
    Function.Injective (K.pure (Δ := X) (A := Y)) :=
  Silmaril.Proofs.SSA.SameBaseConsequence.pure_injective K h X Y

variable {S : Sig}

theorem sat_grade_iff (I : Categorical (Type u) S) (h : ¬ Thin I.bg) (p : Sentence (direct .pure) S) :
    (((Freyd.iter .pure).categoricalIsos (Type u)).room S).Sat I p ↔
      ((Freyd.pure.categoricalIsos (Type u)).room S).Sat I p :=
  Silmaril.Proofs.SSA.SameBaseConsequence.sat_grade I h p

variable (Γ : Set (Sentence (direct .pure) S)) (p : Sentence (direct .pure) S)

/-- At pure grade, computation and value consequence agree on Set.
Thin backgrounds cannot refute a computation equation. Relations
realize any assignment of the pure primitives faithfully. -/
theorem grade_value_entails_iff :
    (((Freyd.iter.{u,u,u+1} .pure).categoricalIsos (Type u)).room S).Entails Γ p ↔
      ((Freyd.pure.{u,u,u+1}.categoricalIsos (Type u)).room S).Entails Γ p :=
  ⟨fun a => Silmaril.Proofs.SSA.SameBaseConsequence.monadic_grade_to_value (to_monadic a),
    Silmaril.Proofs.SSA.SameBaseConsequence.value_to_grade⟩

/-- All interpretations, all signatures and arbitrary linked premises. -/
theorem grade_entails_iff :
    (((Freyd.iter .pure).monadicIsos (Type u)).room S).Entails Γ p ↔
      (((Freyd.iter.{u,u,u+1} .pure).categoricalIsos (Type u)).room S).Entails Γ p :=
  ⟨fun a => (grade_value_entails_iff Γ p).mpr
    (Silmaril.Proofs.SSA.SameBaseConsequence.monadic_grade_to_value a), to_monadic⟩

end Silmaril.SSA.SameBaseConsequence
