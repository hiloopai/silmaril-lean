module

public import Silmaril.SSA.Krishnaswami.Nom.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Elgot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Complete Elgot monads on nominal sets, and their morphisms (model 5.1, 5.8; theorems (G1), (G2))

A monad with iteration, as a Kleisli triple, in the form that `Seg`, the trees and `R` are to be
instances of, and between which results are to be moved along morphisms.

* `FsFun 𝔸 u`: the function `u` has a finite support: a permutation that fixes it commutes
  with `u`.
* `ElgotMonad 𝔸`: a *complete Elgot monad* on the nominal sets over `𝔸` ([GRSJ] 5.1): a unit, `bind`
  and `dagger`, with the laws of a monad and fixpoint, naturality, codiagonal and uniformity.
  "Complete": `dagger` is defined for every body, with no guardedness condition.

  The Kleisli maps of a monad on nominal sets are the finitely supported ones, and `bind` chooses
  names apart from its function.  So the structure has a class of *admissible* Kleisli maps
  (`Adm`): `bind` and `dagger` are total, and the laws are asked of admissible maps.  `Adm` is closed
  under what the laws are made of (`adm_ret`, `adm_const`, `adm_comp`, `adm_elim`, `adm_bind`,
  `adm_dagger`).  A
  monad on sets is the case in which `T X` does not depend on the action on `X` and every map is
  admissible.
* `ElgotMonad.Hom M N`: a morphism: a map `M.T X → N.T X` for each `X` that keeps the unit, `bind`
  and `dagger`, and takes admissible maps to admissible maps.  `Hom.id`, `Hom.comp`.
* `ElgotMonad.dagger_dinat`: dinaturality, which follows from the four laws.

The strength of [GRSJ] is not a field: the Kleisli maps here are functions, and `adm_bind` is for a
function with a parameter.
-/

@[expose] public section

universe a u v w

namespace SSA

open Nom

/-- `u` has a finite support: some finite set of names such that every permutation that fixes it
commutes with `u`. -/
def FsFun (𝔸 : Type a) {X Y : Type*} [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y]
    (u : X → Y) : Prop :=
  ∃ s : Finset 𝔸, ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x, π • u x = u (π • x)

section FsFun

variable {𝔸 : Type a} {X Y Z : Type*}

/-- An equivariant function has a finite support. -/
theorem FsFun.of_equivariant [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] {u : X → Y}
    (h : ∀ (π : FinPerm 𝔸) (x : X), π • u x = u (π • x)) : FsFun 𝔸 u :=
  ⟨∅, fun π _ x => h π x⟩

theorem FsFun.id [MulAction (FinPerm 𝔸) X] : FsFun 𝔸 (fun x : X => x) :=
  .of_equivariant fun _ _ => rfl

/-- A constant function has a finite support, if its value has one. -/
theorem FsFun.const [DecidableEq 𝔸] [MulAction (FinPerm 𝔸) X] [Nominal 𝔸 Y] (y : Y) : FsFun 𝔸 (fun _ : X => y) := by
  obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) y
  exact ⟨s, fun π hπ _ => hs π fun a ha => hπ a (Finset.mem_coe.1 ha)⟩

end FsFun

/-- A complete Elgot monad on the nominal sets over `𝔸`, as a Kleisli triple with a class of
admissible Kleisli maps. -/
structure ElgotMonad (𝔸 : Type a) [DecidableEq 𝔸] where
  /-- the computations with results in `X` -/
  T : (X : Type u) → [Nominal 𝔸 X] → Type v
  /-- the unit -/
  ret : {X : Type u} → [Nominal 𝔸 X] → X → T X
  /-- sequencing -/
  bind : {X Y : Type u} → [Nominal 𝔸 X] → [Nominal 𝔸 Y] → T X → (X → T Y) → T Y
  /-- iteration: `f†` -/
  dagger : {X Y : Type u} → [Nominal 𝔸 X] → [Nominal 𝔸 Y] → (X → T (Y ⊕ X)) → X → T Y
  /-- the admissible Kleisli maps -/
  Adm : {X Y : Type u} → [Nominal 𝔸 X] → [Nominal 𝔸 Y] → (X → T Y) → Prop
  /-- the unit is admissible -/
  adm_ret : ∀ {X : Type u} [Nominal 𝔸 X], Adm (ret : X → T X)
  /-- a constant map is admissible: every computation has a finite support -/
  adm_const : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] (m : T Y), Adm fun _ : X => m
  /-- an admissible map after a function with finite support -/
  adm_comp : ∀ {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {f : Y → T Z}
    {t : X → Y}, Adm f → FsFun 𝔸 t → Adm fun x => f (t x)
  /-- the copairing of admissible maps -/
  adm_elim : ∀ {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {f : X → T Z}
    {g : Y → T Z}, Adm f → Adm g → Adm (Sum.elim f g)
  /-- sequencing of admissible maps, the second with a parameter -/
  adm_bind : ∀ {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {f : X → T Y}
    {g : X → Y → T Z}, Adm f → Adm (fun p : X × Y => g p.1 p.2) → Adm fun x => bind (f x) (g x)
  /-- the iteration of an admissible map -/
  adm_dagger : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → T (Y ⊕ X)},
    Adm f → Adm (dagger f)
  /-- left unit -/
  ret_bind : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → T Y} (x : X),
    Adm f → bind (ret x) f = f x
  /-- right unit -/
  bind_ret : ∀ {X : Type u} [Nominal 𝔸 X] (m : T X), bind m ret = m
  /-- associativity -/
  bind_assoc : ∀ {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] (m : T X)
    {f : X → T Y} {g : Y → T Z}, Adm f → Adm g →
    bind (bind m f) g = bind m fun x => bind (f x) g
  /-- fixpoint: `f† = f ; [ret, f†]` -/
  dagger_fix : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → T (Y ⊕ X)} (x : X),
    Adm f → dagger f x = bind (f x) (Sum.elim ret (dagger f))
  /-- naturality: `f† ; g = (f ; [g ; inl, inr])†` -/
  dagger_nat : ∀ {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {f : X → T (Y ⊕ X)} {g : Y → T Z} (x : X), Adm f → Adm g →
    bind (dagger f x) g =
      dagger (fun x => bind (f x)
        (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x
  /-- codiagonal: `(f†)† = (f ; [id, inr])†` -/
  dagger_codiag : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → T ((Y ⊕ X) ⊕ X)}
    (x : X), Adm f →
    dagger (dagger f) x = dagger (fun x => bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x
  /-- uniformity: if `f ∘ t = g ; (id + t)` then `f† ∘ t = g†` -/
  dagger_unif : ∀ {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {f : X → T (Y ⊕ X)} {g : Z → T (Y ⊕ Z)} {t : Z → X}, Adm f → Adm g → FsFun 𝔸 t →
    (∀ z, f (t z) = bind (g z)
      (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z')))) →
    ∀ z, dagger f (t z) = dagger g z

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸]

/-! ## Morphisms -/

/-- A morphism of complete Elgot monads. -/
structure Hom (M : ElgotMonad.{a, u, v} 𝔸) (N : ElgotMonad.{a, u, w} 𝔸) where
  /-- the map on computations -/
  app : {X : Type u} → [Nominal 𝔸 X] → M.T X → N.T X
  /-- it takes admissible maps to admissible maps -/
  adm : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → M.T Y},
    M.Adm f → N.Adm fun x => app (f x)
  /-- it keeps the unit -/
  app_ret : ∀ {X : Type u} [Nominal 𝔸 X] (x : X), app (M.ret x) = N.ret x
  /-- it keeps sequencing -/
  app_bind : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] (m : M.T X) {f : X → M.T Y},
    M.Adm f → app (M.bind m f) = N.bind (app m) fun x => app (f x)
  /-- it keeps iteration -/
  app_dagger : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → M.T (Y ⊕ X)} (x : X),
    M.Adm f → app (M.dagger f x) = N.dagger (fun x => app (f x)) x

namespace Hom

universe w'

/-- The identity morphism. -/
def id (M : ElgotMonad.{a, u, v} 𝔸) : Hom M M where
  app m := m
  adm h := h
  app_ret _ := rfl
  app_bind _ _ _ := rfl
  app_dagger _ _ := rfl

/-- The composite of two morphisms. -/
def comp {M : ElgotMonad.{a, u, v} 𝔸} {N : ElgotMonad.{a, u, w} 𝔸} {K : ElgotMonad.{a, u, w'} 𝔸}
    (G : Hom N K) (F : Hom M N) : Hom M K where
  app m := G.app (F.app m)
  adm h := G.adm (F.adm h)
  app_ret x := by rw [F.app_ret, G.app_ret]
  app_bind m _ hf := by rw [F.app_bind m hf, G.app_bind _ (F.adm hf)]
  app_dagger x hf := by rw [F.app_dagger x hf, G.app_dagger x (F.adm hf)]

end Hom

end ElgotMonad

end SSA
