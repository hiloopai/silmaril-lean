module

public import Silmaril.Logic.Institution.Morphism

/-!
# Equations with explicit signature maps

New institution constructions for Neel Krishnaswami's calculi. The local terms
may contain binders or typing derivations. Signature change composes the map
out of their common local signature. See `docs/ssa/guides/ssa-equations.md`.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory Opposite Silmaril.Logic.Institution

universe u v j t m n d

/-- A judgment includes every index that must agree on the two sides of an equation. -/
structure Language (Sign : Type u) where
  Judgment : Sign → Type j
  Term : {S : Sign} → Judgment S → Type t

variable {Sign : Type u} (L : Language.{u, j, t} Sign)

/-- Two terms at the same judgment in the native syntax. -/
structure Equation (S : Sign) where
  judgment : L.Judgment S
  lhs : L.Term judgment
  rhs : L.Term judgment

variable [Category.{v} Sign]

/-- Interpret the local vocabulary of an equation through an explicit signature map. -/
structure Sentence (S : Sign) where
  source : Sign
  link : source ⟶ S
  equation : Equation L source

variable {L} {S T U : Sign}

/-- Use an equation in its own signature. -/
def Equation.native (e : Equation L S) : Sentence L S := ⟨S, 𝟙 S, e⟩

/-- Translate without changing bound variables or local typing evidence. -/
def Sentence.map (f : S ⟶ T) (p : Sentence L S) : Sentence L T :=
  ⟨p.source, p.link ≫ f, p.equation⟩

theorem Sentence.map_id (p : Sentence L S) : p.map (𝟙 S) = p := by
  simp only [map, Category.comp_id]

theorem Sentence.map_comp (f : S ⟶ T) (g : T ⟶ U) (p : Sentence L S) :
    p.map (f ≫ g) = (p.map f).map g := by
  simp only [map, Category.assoc]

theorem Sentence.map_native (p : Sentence L S) : p.equation.native.map p.link = p := by
  simp only [map, Equation.native, Category.id_comp]

/-- A model category with reduct functors and a typed denotation for each native term.
No signature-change or satisfaction law is required of the evaluator. -/
structure Semantics (L : Language.{u, j, t} Sign) where
  models : Signᵒᵖ ⥤ Cat.{m, n}
  Den : {S : Sign} → models.obj (op S) → L.Judgment S → Type d
  eval : {S : Sign} → (M : models.obj (op S)) → {a : L.Judgment S} → L.Term a → Den M a

namespace Semantics

variable (A : Semantics L)

abbrev reduct (f : S ⟶ T) : A.models.obj (op T) ⥤ A.models.obj (op S) :=
  (A.models.map f.op).toFunctor

theorem reduct_id (S : Sign) : A.reduct (𝟙 S) = 𝟭 _ := by
  unfold reduct
  rw [op_id, Functor.map_id]
  rfl

theorem reduct_comp (f : S ⟶ T) (g : T ⟶ U) :
    A.reduct (f ≫ g) = A.reduct g ⋙ A.reduct f := by
  unfold reduct
  rw [op_comp, Functor.map_comp]
  rfl

/-- Native equations compare whole denotations at their common judgment. -/
def Holds (M : A.models.obj (op S)) (e : Equation L S) : Prop :=
  A.eval M e.lhs = A.eval M e.rhs

def room (S : Sign) : Room :=
  ⟨Sentence L S, A.models.obj (op S), fun M p => A.Holds ((A.reduct p.link).obj M) p.equation⟩

theorem sat_native (M : A.models.obj (op S)) (e : Equation L S) :
    (A.room S).Sat M e.native ↔ A.Holds M e := by
  change A.Holds ((A.reduct (𝟙 S)).obj M) e ↔ _
  rw [reduct_id]
  rfl

theorem satisfaction (f : S ⟶ T) (M : A.models.obj (op T)) (p : Sentence L S) :
    (A.room T).Sat M (p.map f) ↔ (A.room S).Sat ((A.reduct f).obj M) p := by
  change A.Holds ((A.reduct (p.link ≫ f)).obj M) p.equation ↔ _
  rw [reduct_comp]
  rfl

def institution : Sign ⥤ Room where
  obj := A.room
  map f := ⟨Sentence.map f, A.reduct f, A.satisfaction f⟩
  map_id S := Room.hom_ext (funext Sentence.map_id) (A.reduct_id S)
  map_comp f g := Room.hom_ext (funext (Sentence.map_comp f g)) (A.reduct_comp f g)

def inst : Inst := ⟨Sign, A.institution⟩

end Semantics

variable {K : Language.{u, j, t} Sign}

/-- Apply a translation in the local vocabulary, keeping the same signature map. -/
def Sentence.translate (F : ∀ X, Equation L X → Equation K X) (p : Sentence L S) :
    Sentence K S :=
  ⟨p.source, p.link, F _ p.equation⟩

end Silmaril.SSA.CalculusInstitution
