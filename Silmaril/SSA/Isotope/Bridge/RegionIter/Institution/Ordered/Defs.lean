module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs

/-! # Ordered rooms: native region and compiled LetIter inequalities

A categorical refinement institution, fixing the computation functor `J`
as #7810 does. A model carries its own chosen hom order:

- `HomOrder C`: a hom preorder on the computation category `C` together with
  the ordered strong Elgot Freyd laws `Ordered.Laws` for that preorder
  (monotone composition, left whiskering, copairing and iteration). The order
  is data of the model; nothing ranges over all orders on a fixed model
  (compare `SSAIter.le_forall_orders_iff`).
- `OrderedRegionModel J P`: a coherent region model with a `HomOrder`.
  `OrderedIterModel J P`: a LetIter-coherent model (`IterModel`) with a
  `HomOrder`.
- Sentences reuse the typed sentence pairs of #7810, read as inequalities
  `left ⊑ right` (`RegionInequality`, `IterInequality`).
- `orderedRegionRoom J P`: a model satisfies `r ⊑ r'` when
  `denoteRegion r ≤ denoteRegion r'` in its chosen order.
  `orderedIterRoom J P`: a model satisfies `a ⊑ b` when every pair of
  derivations of the two sides is ordered.

This is distinct from the undefined-behaviour ordered-algebra institutions
and from observational institutions: satisfaction is the hom order of the
categorical model, not an order on observations or on values.
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Room)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (denote)
open LetIter.LocallyNameless renaming Derivation → IDer

variable {τ ε : Type} [TypeFormers τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- A native region inequality `left ⊑ right`. -/
abbrev RegionInequality (P : InstrSig τ ε) := RegionEquation P

/-- A compiled LetIter inequality `left ⊑ right`. -/
abbrev IterInequality (P : InstrSig τ ε) := IterEquation P

/-- A chosen hom preorder satisfying the ordered strong Elgot Freyd laws. -/
structure HomOrder (C : Type 1) [Category.{0} C] [PremonoidalCategory C] [HasFiniteCoproducts C]
    [Iteration C] where
  ord : ∀ X Y : C, Preorder (X ⟶ Y)
  laws : letI := ord; LetIter.Semantics.Categorical.Ordered.Laws C

section Rooms

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

/-- A coherent region model with a chosen ordered hom structure. -/
structure OrderedRegionModel (P : InstrSig τ ε) where
  model : CoherentRegionModel J P
  order : HomOrder C

/-- A LetIter-coherent model with a chosen ordered hom structure. -/
structure OrderedIterModel (P : InstrSig τ ε) where
  model : IterModel J P
  order : HomOrder C

/-- The discrete category of ordered region models, with small homs. -/
noncomputable abbrev orderedRegionModelCategory (P : InstrSig τ ε) : Cat.{0, 1} :=
  Cat.of (ShrinkHoms (Discrete (OrderedRegionModel J P)))

/-- The discrete category of ordered LetIter-coherent models, with small homs. -/
noncomputable abbrev orderedIterModelCategory (P : InstrSig τ ε) : Cat.{0, 1} :=
  Cat.of (ShrinkHoms (Discrete (OrderedIterModel J P)))

/-- A native region inequality holds in an ordered model. -/
def RegionLe {P : InstrSig τ ε} (K : OrderedRegionModel J P) (e : RegionInequality P) : Prop :=
  letI := K.order.ord
  (letI := K.model.instructions; denoteRegion J K.model.types e.2.1.2) ≤
    (letI := K.model.instructions; denoteRegion J K.model.types e.2.2.2)

/-- A compiled LetIter inequality holds in an ordered model. -/
def IterLe {P : InstrSig τ ε} (K : OrderedIterModel J P) (e : IterInequality P) : Prop :=
  letI := K.order.ord
  ∀ (da : IDer P.Instr Γ₀ e.1.bound e.2.1.1 e.1.result) (db : IDer P.Instr Γ₀ e.1.bound e.2.2.1 e.1.result),
    (letI := K.model.val.instructions; denote J K.model.val.types da) ≤
      (letI := K.model.val.instructions; denote J K.model.val.types db)

/-- Native region inequalities in ordered coherent region models. -/
noncomputable def orderedRegionRoom (P : InstrSig τ ε) : Room.{0, 0, 1} where
  Sen := RegionInequality P
  Mod := orderedRegionModelCategory J P
  Sat K e := RegionLe J (ShrinkHoms.fromShrinkHoms K).as e

/-- Compiled LetIter inequalities in ordered LetIter-coherent models. -/
noncomputable def orderedIterRoom (P : InstrSig τ ε) : Room.{0, 0, 1} where
  Sen := IterInequality P
  Mod := orderedIterModelCategory J P
  Sat K e := IterLe J (ShrinkHoms.fromShrinkHoms K).as e

end Rooms

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
