module

public import Silmaril.SSA.IndexedProducts.Arrows

/-!
# Diagram equations with mixed product and coproduct interfaces

Diagrams need only be functors. Satisfaction on parallel raw arrows is
preserved and reflected even when the model identifies different arrows.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical.Diagram

open CategoryTheory Opposite CalculusInstitution Silmaril.Logic.Institution

universe u v w z m n

variable {S : Type u} [Category.{v} S] {p : Profile}
  (V : S ⥤ Cat.{w,z}) {A : S → Type w} (ρ : ∀ s, A s → V.obj s)
  (B : ∀ s, BinaryChoices (V.obj s)) (L : ∀ s, Layout p (V.obj s))

/-- Judgments are syntax, so different binary types with equal interpretations
remain different judgments. -/
abbrev binary : Language S where
  Judgment s := Ty (A s) × Ty (A s)
  Term {s} j := BinaryArrow (B s) (ρ s) j.1 j.2

/-- The quotient allows either side of a parallel equation to choose its own
spelling and corresponding physical representation. -/
def presentation : TermPresentation (binary V ρ B) where
  Raw {s} j := Arrow (L s) (ρ s) j.1 j.2
  split {s} j := Arrow.split (B s) (L s) (ρ s) j.1 j.2

variable (D : Type m) [Category.{n} D]

/-- Diagrams of the local arrow category, reduced by precomposition. -/
def semantics : Semantics (binary V ρ B) where
  models := V.op ⋙ CalculusInstitution.Diagram.diagrams D
  Den {s} M j := M.obj (Ty.fold (B s).algebra (ρ s) j.1) ⟶ M.obj (Ty.fold (B s).algebra (ρ s) j.2)
  eval M _ f := M.map f

def institution := ((presentation V ρ B L).semantics (semantics V ρ B D)).institution

/-- A natural isomorphism on full rooms, hence also on sentences and model categories. -/
def iso : institution V ρ B L D ≅ (semantics V ρ B D).institution :=
  (presentation V ρ B L).iso (semantics V ρ B D)

/-- Construct a sentence from two raw arrows at the same normalized judgment. -/
def equation {s t : S} (link : s ⟶ t) {X Y : Ty (A s)}
    (f g : Arrow (L s) (ρ s) X Y) : Sentence (presentation V ρ B L).language t :=
  let k := Arrow.split (B s) (L s) (ρ s) X Y
  ⟨s, link, ⟨(X, Y), k.classOf f, k.classOf g⟩⟩

variable {D} {s t : S} (link : s ⟶ t) {X Y : Ty (A s)}

/-- Compare the images of parallel arrows directly in the reduct diagram.
The endpoint conversions cancel even for a nonfaithful signature map or model. -/
theorem sat_parallel (M : V.obj t ⥤ D) (x : Port p X) (y : Port p Y)
    (f g : x.obj (L s) (ρ s) ⟶ y.obj (L s) (ρ s)) :
    ((institution V ρ B L D).obj t).Sat M (equation V ρ B L link ⟨x, y, f⟩ ⟨x, y, g⟩) ↔
      M.map ((V.map link).toFunctor.map f) = M.map ((V.map link).toFunctor.map g) :=
  Arrow.map_eq_iff (B s) (L s) (ρ s) ((V.map link).toFunctor ⋙ M) x y f g

/-- The identity diagram separates any two different expanded arrows. -/
theorem separates (f g : Arrow (L s) (ρ s) X Y) :
    ((institution V ρ B L (V.obj s)).obj s).Sat (𝟭 (V.obj s)) (equation V ρ B L (𝟙 s) f g) ↔
      Arrow.expand (B s) (L s) (ρ s) f = Arrow.expand (B s) (L s) (ρ s) g :=
  ((presentation V ρ B L).semantics (semantics V ρ B (V.obj s))).sat_native _ _

/-- The equality test is on expanded arrows after applying the link. -/
def inline (f : Arrow (L s) (ρ s) X Y) :=
  (V.map link).toFunctor.map (Arrow.expand (B s) (L s) (ρ s) f)

theorem sat_iff (M : V.obj t ⥤ D) (f g : Arrow (L s) (ρ s) X Y) :
    ((institution V ρ B L D).obj t).Sat M (equation V ρ B L link f g) ↔
      M.map (inline V ρ B L link f) = M.map (inline V ρ B L link g) := Iff.rfl

/-- Completeness uses the identity diagram in the target signature. A single
nonfaithful model need not reflect equality. -/
theorem valid_iff (f g : Arrow (L s) (ρ s) X Y) :
    (∀ M : V.obj t ⥤ V.obj t,
      ((institution V ρ B L (V.obj t)).obj t).Sat M (equation V ρ B L link f g)) ↔
      inline V ρ B L link f = inline V ρ B L link g :=
  ⟨fun h => h (𝟭 _), fun h M => congrArg M.map h⟩

section Decidable

variable [arrowEq : DecidableEq ((V.map link).toFunctor.obj (Ty.fold (B s).algebra (ρ s) X) ⟶
  (V.map link).toFunctor.obj (Ty.fold (B s).algebra (ρ s) Y))]

/-- Validate an equation when the target supplies decidable arrow equality. -/
def validate (f g : Arrow (L s) (ρ s) X Y) : Bool :=
  decide (inline V ρ B L link f = inline V ρ B L link g)

theorem validate_sound (f g : Arrow (L s) (ρ s) X Y) (h : validate V ρ B L link f g = true)
    (M : V.obj t ⥤ D) : ((institution V ρ B L D).obj t).Sat M (equation V ρ B L link f g) :=
  (sat_iff V ρ B L link M f g).2 (congrArg M.map (of_decide_eq_true h))

theorem validate_iff (f g : Arrow (L s) (ρ s) X Y) :
    validate V ρ B L link f g = true ↔ ∀ M : V.obj t ⥤ V.obj t,
      ((institution V ρ B L (V.obj t)).obj t).Sat M (equation V ρ B L link f g) :=
  decide_eq_true_iff.trans (valid_iff V ρ B L link f g).symm

end Decidable
end Silmaril.SSA.IndexedProducts.Categorical.Diagram
