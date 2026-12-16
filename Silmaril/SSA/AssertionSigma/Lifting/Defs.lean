module

public import Silmaril.SSA.AssertionSigma.Dominance.Thms

/-! # Lifting by open partial elements (*SSA v2*, `lab-sigma.md` §2.1) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) {A B : PSh C}

/-- At stage i, an open partial element is a partial map out of the representable at i. -/
def liftObj (B : PSh C) : PSh C where
  obj i := D.Map (yoneda.obj i.unop) B
  map f := ↾fun p => (D.ofHom (yoneda.map f.unop)).comp p
  map_id i := by ext p : 3; simp
  map_comp f g := by ext p : 3; simp [ofHom_comp, comp_assoc]

/-- Restrict an open map to each generalized element of its source. -/
def classify (p : D.Map A B) : A ⟶ D.liftObj B where
  app i := ↾fun x => (D.ofHom (yonedaEquiv.symm x)).comp p
  naturality i j f := by
    ext x : 3
    change _ = (D.ofHom (yoneda.map f.unop)).comp ((D.ofHom (yonedaEquiv.symm x)).comp p)
    rw [← comp_assoc, ← ofHom_comp, yonedaEquiv_symm_naturality_left]; rfl

/-- The partial element associated to an input at one stage. -/
def element (g : A ⟶ D.liftObj B) {i : C} (x : A.obj (op i)) : D.Map (yoneda.obj i) B :=
  g.app (op i) x

theorem element_restrict (g : A ⟶ D.liftObj B) {i j : C} (f : j ⟶ i) (x : A.obj (op i)) :
    D.element g (A.map f.op x) = (D.ofHom (yoneda.map f)).comp (D.element g x) :=
  g.naturality_apply f.op x

theorem element_at_id (g : A ⟶ D.liftObj B) {i j : C} (f : j ⟶ i) (x : A.obj (op i)) :
    (D.element g (A.map f.op x)).val j (𝟙 j) = (D.element g x).val j f := by
  rw [element_restrict, ofHom_comp_val]
  exact congrArg _ (Category.id_comp f)

/-- Recover the graph by evaluating a partial element at the identity. -/
def decodedGraph (g : A ⟶ D.liftObj B) : PartialGraph A B where
  val i x := (D.element g x).val i (𝟙 i)
  single a b := (D.element g _).single a b
  restrict f x _ h := by
    rw [element_at_id]
    simpa using (D.element g x).restrict f h

theorem decoded_domain (g : A ⟶ D.liftObj B) {i : C} (x : A.obj (op i)) :
    (D.decodedGraph g).domain x = (D.element g x).toPartialGraph.domain (𝟙 i) := by
  ext j f
  simp [PartialGraph.domain, decodedGraph, element_at_id]

def decode (g : A ⟶ D.liftObj B) : D.Map A B where
  toPartialGraph := D.decodedGraph g
  domain_open x := by rw [decoded_domain]; exact (D.element g x).domain_open _

/-- Terminal presheaf. -/
abbrev one (C : Type u) [SmallCategory C] : PSh C := (Functor.const _).obj PUnit

/-- The subpresheaf of admissible truth values, with restriction by pullback. -/
def sigma : PSh C where
  obj i := {p : Sieve i.unop // D.Open p}
  map f := ↾fun p => ⟨p.val.pullback f.unop, D.stable f.unop p.property⟩
  map_id _ := by ext p : 3; exact Subtype.ext Sieve.pullback_id
  map_comp _ _ := by ext p : 3; exact Subtype.ext (Sieve.pullback_comp _)

/-- The domain of a partial element of the terminal presheaf. -/
def truth {i : C} (p : D.Map (yoneda.obj i) (one C)) : {q : Sieve i // D.Open q} :=
  ⟨p.toPartialGraph.domain (𝟙 i), p.domain_open _⟩

theorem truth_apply {i j : C} (p : D.Map (yoneda.obj i) (one C)) (f : j ⟶ i) :
    (D.truth p).val f ↔ (p.val j f).Nonempty := by
  change (p.val j (f ≫ 𝟙 i)).Nonempty ↔ _
  rw [Category.comp_id]

/-- The unique possible output occurs precisely at the arrows of the sieve. -/
def truthGraph {i : C} (q : Sieve i) : PartialGraph (yoneda.obj i) (one C) where
  val _ f := {_y | q f}
  single _ _ := PUnit.ext _ _
  restrict g _ _ h := q.downward_closed h g

theorem truthGraph_domain {i j : C} (q : Sieve i) (f : j ⟶ i) :
    (truthGraph q).domain f = q.pullback f := by
  ext k g
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩

def ofTruth {i : C} (q : {s : Sieve i // D.Open s}) : D.Map (yoneda.obj i) (one C) where
  toPartialGraph := truthGraph q.val
  domain_open f := by rw [truthGraph_domain]; exact D.stable f q.property

end Silmaril.SSA.AssertionSigma.Dominance
