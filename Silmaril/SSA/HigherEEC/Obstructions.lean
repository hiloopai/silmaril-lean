module

public import Silmaril.SSA.HigherEEC.TypesThms
public import Silmaril.SSA.Krishnaswami.Model.RelEEC.Thms
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Basic.Countable.Basic

/-!
# Models testing the limits of function encoding

The terminal computation category admits every power, copower and
iterator, independently of closure of the base. We use it only for
counterexamples. First-order data types can also be tested in the
nontrivial relational model.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Obstructions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model ElgotModel IterOn Distributive Sig)

universe u v

variable (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- One computation object. Its hom object is terminal in the value category. -/
def point : Model V where
  Obj := PUnit
  hom _ _ := 𝟙_ V
  id _ := toUnit _
  comp _ _ := toUnit _
  reidx_comp _ _ _ := toUnit_unique _ _
  id_comp _ := toUnit_unique _ _
  comp_id _ := toUnit_unique _ _
  assoc _ _ _ := rfl
  I := .unit
  R := .unit
  prod _ _ := .unit
  pfst _ _ := toUnit _
  psnd _ _ := toUnit _
  pair _ _ := toUnit _
  pair_fst _ _ := toUnit_unique _ _
  pair_snd _ _ := toUnit_unique _ _
  pair_ext _ _ := toUnit_unique _ _
  top := .unit
  bang _ := toUnit _
  top_ext := toUnit_unique
  coprod _ _ := .unit
  cinl _ _ := toUnit _
  cinr _ _ := toUnit _
  copair _ _ := toUnit _
  inl_copair _ _ := toUnit_unique _ _
  inr_copair _ _ := toUnit_unique _ _
  copair_ext _ _ := toUnit_unique _ _
  empty := .unit
  init _ := toUnit _
  empty_ext := toUnit_unique
  pow _ _ := .unit
  ev _ _ := toUnit _
  cur _ := toUnit _
  cur_ev _ := toUnit_unique _ _
  pow_ext _ := toUnit_unique _ _
  cop _ _ := .unit
  inn _ _ := toUnit _
  cocur _ := toUnit _
  inn_cocur _ := toUnit_unique _ _
  cop_ext _ := toUnit_unique _ _

def pointIter : IterOn (point V).Kd where
  iter _ := toUnit _
  reidx_iter _ _ := toUnit_unique _ _
  iter_fix _ := toUnit_unique _ _
  iter_bind _ _ := toUnit_unique _ _
  iter_codiag _ := toUnit_unique _ _
  iter_unif _ _ _ _ := toUnit_unique _ _

def pointModel : ElgotModel V := ⟨point V, pointIter V, pointIter V⟩

/-- Finite subsets of the naturals together with the whole space, ordered by inclusion. -/
abbrev Sets := WithTop (Finset ℕ)

open scoped CategoryTheory.SemilatticeInf

noncomputable scoped instance : Distributive Sets where
  zero := ⊥
  sum := (· ⊔ ·)
  inl _ _ := homOfLE le_sup_left
  inr _ _ := homOfLE le_sup_right
  case {Δ A B C} f g := homOfLE (by
    change Δ ⊓ (A ⊔ B) ≤ C
    rw [inf_sup_left]
    exact sup_le (leOfHom f) (leOfHom g))
  inl_case _ _ := Subsingleton.elim _ _
  inr_case _ _ := Subsingleton.elim _ _
  case_ext _ _ := Subsingleton.elim _ _
  abort := homOfLE (le_trans inf_le_right bot_le)
  abort_ext _ _ := Subsingleton.elim _ _

def atom (n : ℕ) : Sets := ↑({n} : Finset ℕ)

abbrev sorts (B : Type) : Sig := ⟨B, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

abbrev oneSort := sorts Unit

def interpretation {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    (N : ElgotModel V) (A : V) : _root_.SSA.EEC.Interp oneSort N where
  base _ := A
  pop x := x.elim
  eopD x := x.elim
  eopL x := x.elim

/-- A base sort for each singleton, so the obstruction is visible in native contexts. -/
noncomputable def setsInterp : _root_.SSA.EEC.Interp (sorts ℕ) (pointModel Sets) where
  base := atom
  pop x := x.elim
  eopD x := x.elim
  eopL x := x.elim

abbrev endofunction : Value oneSort.Base := .fn (.base ()) (.base ())

end Silmaril.SSA.HigherEEC.Obstructions
