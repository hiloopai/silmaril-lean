module

/-!
# Semantic interface for the duoidal calculus

The interface is stated on actual objects and homs. Its fields can be filled
from a non-strict category API by supplying the two monoidal structures on one
category and the directed lax structure maps with their commuting diagrams.

The coherence diagrams follow Aguiar and Mahajan's lax 2-monoidal categories,
with their `⋄` written `⋆` here and their `⋆` written `⊗`.
[Monoidal Functors, Species and Hopf Algebras, §6.1](https://pi.math.cornell.edu/~maguiar/a.pdf)
-/

public section

namespace Silmaril.Calculi.Duoidal

universe u v

/-- Local category interface, with composition in diagrammatic order. -/
structure Category (O : Type u) where
  Hom : O → O → Type v
  id (A : O) : Hom A A
  comp {A B C : O} : Hom A B → Hom B C → Hom A C
  id_comp {A B : O} (f : Hom A B) : comp (id A) f = f
  comp_id {A B : O} (f : Hom A B) : comp f (id B) = f
  comp_assoc {A B C D : O} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    comp (comp f g) h = comp f (comp g h)

section

variable {O : Type u} (K : Category.{u, v} O)

local infixr:80 " ≫ " => K.comp

structure Iso (A B : O) where
  hom : K.Hom A B
  inv : K.Hom B A
  hom_inv : hom ≫ inv = K.id A
  inv_hom : inv ≫ hom = K.id B

/-- A bifunctor with its unit and natural structural isomorphisms. -/
structure Monoidal where
  obj : O → O → O
  unit : O
  map {A B C D : O} : K.Hom A B → K.Hom C D → K.Hom (obj A C) (obj B D)
  map_id (A B : O) : map (K.id A) (K.id B) = K.id (obj A B)
  map_comp {A B C D E F : O}
      (f : K.Hom A B) (g : K.Hom B C) (h : K.Hom D E) (k : K.Hom E F) :
    map (f ≫ g) (h ≫ k) = map f h ≫ map g k
  assoc (A B C : O) : Iso K (obj (obj A B) C) (obj A (obj B C))
  leftUnitor (A : O) : Iso K (obj unit A) A
  rightUnitor (A : O) : Iso K (obj A unit) A
  assoc_natural {A A' B B' C C' : O} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C') :
    map (map f g) h ≫ (assoc A' B' C').hom = (assoc A B C).hom ≫ map f (map g h)
  leftUnitor_natural {A B : O} (f : K.Hom A B) :
    map (K.id unit) f ≫ (leftUnitor B).hom = (leftUnitor A).hom ≫ f
  rightUnitor_natural {A B : O} (f : K.Hom A B) :
    map f (K.id unit) ≫ (rightUnitor B).hom = (rightUnitor A).hom ≫ f
  triangle (A B : O) :
    (assoc A unit B).hom ≫ map (K.id A) (leftUnitor B).hom =
      map (rightUnitor A).hom (K.id B)
  pentagon (A B C D : O) :
    (assoc (obj A B) C D).hom ≫ (assoc A B (obj C D)).hom =
      map (assoc A B C).hom (K.id D) ≫ (assoc A (obj B C) D).hom ≫
        map (K.id A) (assoc B C D).hom

variable (seq par : Monoidal K)

local infixr:70 " ⋆ " => seq.obj
local infixr:70 " ⊗ " => par.obj
local infixr:70 " ⋆ₘ " => seq.map
local infixr:70 " ⊗ₘ " => par.map
local notation "I" => seq.unit
local notation "J" => par.unit

/-- Lax monoidal structure on the parallel tensor and parallel unit, using the
sequential structure. The parallel associator and unitors are monoidal. -/
structure DuoidalCoherence where
  chi (A B C D : O) : K.Hom ((A ⊗ B) ⋆ (C ⊗ D)) ((A ⋆ C) ⊗ (B ⋆ D))
  mu : K.Hom (J ⋆ J) J
  delta : K.Hom I (I ⊗ I)
  u : K.Hom I J
  chi_natural {A A' B B' C C' D D' : O}
      (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C') (k : K.Hom D D') :
    ((f ⊗ₘ g) ⋆ₘ (h ⊗ₘ k)) ≫ chi A' B' C' D' =
      chi A B C D ≫ ((f ⋆ₘ h) ⊗ₘ (g ⋆ₘ k))
  chi_assoc (A B C D E F : O) :
    (chi A B C D ⋆ₘ K.id (E ⊗ F)) ≫ chi (A ⋆ C) (B ⋆ D) E F ≫
        ((seq.assoc A C E).hom ⊗ₘ (seq.assoc B D F).hom) =
      (seq.assoc (A ⊗ B) (C ⊗ D) (E ⊗ F)).hom ≫ (K.id (A ⊗ B) ⋆ₘ chi C D E F) ≫
        chi A B (C ⋆ E) (D ⋆ F)
  chi_leftUnit (A B : O) :
    (delta ⋆ₘ K.id (A ⊗ B)) ≫ chi I I A B ≫
        ((seq.leftUnitor A).hom ⊗ₘ (seq.leftUnitor B).hom) =
      (seq.leftUnitor (A ⊗ B)).hom
  chi_rightUnit (A B : O) :
    (K.id (A ⊗ B) ⋆ₘ delta) ≫ chi A B I I ≫
        ((seq.rightUnitor A).hom ⊗ₘ (seq.rightUnitor B).hom) =
      (seq.rightUnitor (A ⊗ B)).hom
  mu_assoc :
    (mu ⋆ₘ K.id J) ≫ mu = (seq.assoc J J J).hom ≫ (K.id J ⋆ₘ mu) ≫ mu
  mu_leftUnit : (u ⋆ₘ K.id J) ≫ mu = (seq.leftUnitor J).hom
  mu_rightUnit : (K.id J ⋆ₘ u) ≫ mu = (seq.rightUnitor J).hom
  par_assoc_binary (A B C D E F : O) :
    chi (A ⊗ B) C (D ⊗ E) F ≫ (chi A B D E ⊗ₘ K.id (C ⋆ F)) ≫
        (par.assoc (A ⋆ D) (B ⋆ E) (C ⋆ F)).hom =
      ((par.assoc A B C).hom ⋆ₘ (par.assoc D E F).hom) ≫
        chi A (B ⊗ C) D (E ⊗ F) ≫ (K.id (A ⋆ D) ⊗ₘ chi B C E F)
  par_assoc_nullary :
    delta ≫ (delta ⊗ₘ K.id I) ≫ (par.assoc I I I).hom = delta ≫ (K.id I ⊗ₘ delta)
  par_leftUnitor_binary (A B : O) :
    chi J A J B ≫ (mu ⊗ₘ K.id (A ⋆ B)) ≫ (par.leftUnitor (A ⋆ B)).hom =
      (par.leftUnitor A).hom ⋆ₘ (par.leftUnitor B).hom
  par_leftUnitor_nullary :
    delta ≫ (u ⊗ₘ K.id I) ≫ (par.leftUnitor I).hom = K.id I
  par_rightUnitor_binary (A B : O) :
    chi A J B J ≫ (K.id (A ⋆ B) ⊗ₘ mu) ≫ (par.rightUnitor (A ⋆ B)).hom =
      (par.rightUnitor A).hom ⋆ₘ (par.rightUnitor B).hom
  par_rightUnitor_nullary :
    delta ≫ (K.id I ⊗ₘ u) ≫ (par.rightUnitor I).hom = K.id I

end

structure Model (O : Type u) where
  category : Category.{u, v} O
  seq : Monoidal category
  par : Monoidal category
  duoidal : DuoidalCoherence category seq par

/-- A duoidal category enriched in posets. Every hom has a partial order,
and composition and both tensor bifunctors are jointly monotone. -/
structure PosModel (O : Type u) extends Model.{u, v} O where
  le {A B : O} : category.Hom A B → category.Hom A B → Prop
  le_refl {A B : O} (f : category.Hom A B) : le f f
  le_trans {A B : O} {f g h : category.Hom A B} : le f g → le g h → le f h
  le_antisymm {A B : O} {f g : category.Hom A B} : le f g → le g f → f = g
  comp_mono {A B D : O} {f f' : category.Hom A B} {g g' : category.Hom B D} :
    le f f' → le g g' → le (category.comp f g) (category.comp f' g')
  seq_mono {A B D E : O} {f f' : category.Hom A B} {g g' : category.Hom D E} :
    le f f' → le g g' → le (seq.map f g) (seq.map f' g')
  par_mono {A B D E : O} {f f' : category.Hom A B} {g g' : category.Hom D E} :
    le f f' → le g g' → le (par.map f g) (par.map f' g')

end Silmaril.Calculi.Duoidal
