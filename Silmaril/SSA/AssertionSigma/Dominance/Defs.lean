module

public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Open domains in presheaves

Neel Krishnaswami, *SSA v2*, `notes/lab-sigma.md` §2, following
Giuseppe Rosolini. We use sieves for the subobject classifier of a
presheaf category. A partial map is given by a natural graph.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

open CategoryTheory Opposite

universe u

/-- The internal dominance condition in stages. The premise on `q`
tests membership in Σ only after a restriction that makes `p` true. -/
structure Dominance (C : Type u) [SmallCategory C] where
  Open {i : C} : Sieve i → Prop
  top_open (i : C) : Open (⊤ : Sieve i)
  stable {i j : C} {p : Sieve i} (f : j ⟶ i) : Open p → Open (p.pullback f)
  local_inf {i : C} (p q : Sieve i) : Open p →
    (∀ ⦃j : C⦄ (f : j ⟶ i), p f → Open (q.pullback f)) → Open (p ⊓ q)

namespace Dominance

variable {C : Type u} [SmallCategory C]

/-- All truth values, including all stage-dependent ones. -/
def all (C : Type u) [SmallCategory C] : Dominance C where
  Open _ := True
  top_open _ := trivial
  stable _ _ := trivial
  local_inf _ _ _ _ := trivial

/-- Only truth is observable. Falsity and an empty domain are not required. -/
def total (C : Type u) [SmallCategory C] : Dominance C where
  Open p := p = ⊤
  top_open _ := rfl
  stable f h := by rw [h, Sieve.pullback_top]
  local_inf p q h k := by
    subst p
    simpa using k (𝟙 _) trivial

abbrev PSh (C : Type u) [SmallCategory C] := Cᵒᵖ ⥤ Type u

variable (D : Dominance C) {A B E : PSh C}

/-- A subpresheaf of pairs that is functional at every stage. -/
@[ext] structure PartialGraph (A B : PSh C) where
  val (i : C) : A.obj (op i) → Set (B.obj (op i))
  single {i : C} {x y y'} : y ∈ val i x → y' ∈ val i x → y = y'
  restrict {i j : C} (f : j ⟶ i) {x y} :
    y ∈ val i x → B.map f.op y ∈ val j (A.map f.op x)

/-- Truth of definedness for an element under all further restrictions. -/
def PartialGraph.domain (p : PartialGraph A B) {i : C} (x : A.obj (op i)) : Sieve i where
  arrows j f := (p.val j (A.map f.op x)).Nonempty
  downward_closed h g := by
    obtain ⟨y, hy⟩ := h
    exact ⟨B.map g.op y, by simpa using p.restrict g hy⟩

/-- A partial map with open domain. -/
@[ext] structure Map (A B : PSh C) extends PartialGraph A B where
  domain_open {i : C} (x : A.obj (op i)) : D.Open (toPartialGraph.domain x)

theorem open_of_id {i : C} {p : Sieve i} (h : p (𝟙 i)) : D.Open p :=
  (Sieve.id_mem_iff_eq_top.mp h).symm ▸ D.top_open i

/-- Any natural transformation is a total map with an open domain. -/
def ofHom (f : A ⟶ B) : D.Map A B where
  val i x := {f.app (op i) x}
  single a b := a.trans b.symm
  restrict g _ _ e := by rw [Set.mem_singleton_iff.mp e]; simp
  domain_open _ := D.open_of_id ⟨_, rfl⟩

/-- Sequential relational composition before proving openness of the composite. -/
def PartialGraph.comp (p : PartialGraph A B) (q : PartialGraph B E) : PartialGraph A E where
  val i x := {z | ∃ y ∈ p.val i x, z ∈ q.val i y}
  single a b := by
    obtain ⟨_, h, k⟩ := a
    obtain ⟨_, h', k'⟩ := b
    exact q.single k (p.single h' h ▸ k')
  restrict f _ _ h := by
    obtain ⟨y, a, b⟩ := h
    exact ⟨B.map f.op y, p.restrict f a, q.restrict f b⟩

end Dominance

end Silmaril.SSA.AssertionSigma
