module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSatisfaction
public import Silmaril.SSA.CalculusInstitution.KleisliImageSurjectivity

/-! # Comparing unrestricted consequence on a fixed value category -/

public section

namespace Silmaril.SSA.SameBaseConsequence

open CategoryTheory MonoidalCategory _root_.SSA Silmaril.SSA.CalculusInstitution
open Freyd.KleisliImage

universe u v z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {L : Language.{1, 0, 0} Sig} {F : Freyd.Fragment.{v, v, u, z} L} {S : Sig}
  {Γ : Set (Sentence L S)} {p : Sentence L S}

/-- Every monadic countermodel is already a categorical countermodel. -/
theorem to_monadic (h : ((F.categoricalIsos V).room S).Entails Γ p) :
    ((F.monadicIsos V).room S).Entails Γ p :=
  fun M => h ((embed V S).obj M)

/-- An exact condition on model theories. Each categorical theory must
be the intersection of all monadic theories containing it. This permits
different monadic witnesses for different refuted equations. -/
theorem same_consequence_iff (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] (F : Freyd.Fragment.{v, v, u, z} L) (S : Sig) :
    (∀ Γ p, ((F.monadicIsos V).room S).Entails Γ p ↔ ((F.categoricalIsos V).room S).Entails Γ p) ↔
      ∀ I : Categorical V S, ((F.monadicIsos V).room S).IsClosed {p | ((F.categoricalIsos V).room S).Sat I p} :=
  ⟨fun e I => Set.Subset.antisymm (fun p h => (e _ p).mp h I (fun _ a => a))
    (((F.monadicIsos V).room S).subset_closure _),
   fun e _ p => ⟨fun h I b => (congrArg (fun s : Set (Sentence L S) => p ∈ s) (e I)).mp
      (fun M a => h M (fun q hq => a q (b q hq))), to_monadic⟩⟩

/-- Essential surjectivity is sufficient for isomorphism-invariant tests. -/
theorem of_essSurj (inv : Invariant V F) (surj : (embed V S).EssSurj) :
    ((F.monadicIsos V).room S).Entails Γ p ↔ ((F.categoricalIsos V).room S).Entails Γ p :=
  ⟨fun a I => (monadic_entails_iff inv Γ p).mp a I ((essImage_iff I).mp (surj.mem_essImage I)),
    to_monadic⟩

/-- Applies simultaneously to every signature, including uninhabited components. -/
theorem of_unit_to_zero (inv : Invariant V F) (h : 𝟙_ V ⟶ 𝟘_ V) :
    ((F.monadicIsos V).room S).Entails Γ p ↔ ((F.categoricalIsos V).room S).Entails Γ p :=
  of_essSurj inv (essSurj_of_unit_to_zero V S h)

end Silmaril.SSA.SameBaseConsequence
