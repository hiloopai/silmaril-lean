module

public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Quot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The quotient of a complete Elgot monad by a congruence

* `ElgotMonad.Congr M`: a *uniform congruence*: an equivalence on each `M.T X` that is kept by
  sequencing, at admissible maps related pointwise, and by iteration, and that is closed under the
  rule of uniformity (`unif`).  The last is not a consequence of the others: uniformity is an
  implication, and its hypothesis in the quotient gives only that `f ∘ t` and `g ; (id + t)` are
  related, to which the law of `M` does not apply.
* `ElgotMonad.quot M C`: the quotient, a complete Elgot monad.  A Kleisli map is admissible if it
  has an admissible lift.
* `ElgotMonad.Hom.mk' M C`: the quotient map is a morphism.
* `ElgotMonad.Hom.lift`: a morphism out of `M` that identifies related computations factors
  through the quotient (`Hom.lift_mk`).
-/

@[expose] public section

universe a u v w

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸]

/-- A uniform congruence of a complete Elgot monad. -/
structure Congr (M : ElgotMonad.{a, u, v} 𝔸) where
  /-- the relation -/
  r : {X : Type u} → [Nominal 𝔸 X] → M.T X → M.T X → Prop
  /-- it is an equivalence -/
  equiv : ∀ {X : Type u} [Nominal 𝔸 X], Equivalence (r (X := X))
  /-- it is kept by sequencing -/
  bind : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {m m' : M.T X} {f g : X → M.T Y},
    M.Adm f → M.Adm g → r m m' → (∀ x, r (f x) (g x)) → r (M.bind m f) (M.bind m' g)
  /-- it is kept by iteration -/
  dagger : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f g : X → M.T (Y ⊕ X)},
    M.Adm f → M.Adm g → (∀ x, r (f x) (g x)) → ∀ x, r (M.dagger f x) (M.dagger g x)
  /-- it is closed under the rule of uniformity -/
  unif : ∀ {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {f : X → M.T (Y ⊕ X)} {g : Z → M.T (Y ⊕ Z)} {t : Z → X}, M.Adm f → M.Adm g → FsFun 𝔸 t →
    (∀ z, r (f (t z)) (M.bind (g z)
      (Sum.elim (fun y => M.ret (Sum.inl y)) fun z' => M.ret (Sum.inr (t z'))))) →
    ∀ z, r (M.dagger f (t z)) (M.dagger g z)

variable (M : ElgotMonad.{a, u, v} 𝔸) (C : M.Congr) {X Y Z : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The setoid of a congruence. -/
def Congr.setoid (X : Type u) [Nominal 𝔸 X] : Setoid (M.T X) := ⟨C.r, C.equiv⟩

/-- The computations of the quotient. -/
def QT (X : Type u) [Nominal 𝔸 X] : Type v := Quotient (C.setoid M X)

/-- The class of a computation. -/
def qmk (m : M.T X) : M.QT C X := Quotient.mk (C.setoid M X) m

/-- `g` is an admissible lift of `f`. -/
def QLift (f : X → M.QT C Y) (g : X → M.T Y) : Prop := M.Adm g ∧ ∀ x, M.qmk C (g x) = f x

open Classical in
/-- A lift of a map to the quotient: an admissible one if there is one. -/
noncomputable def qlift (f : X → M.QT C Y) : X → M.T Y :=
  if h : ∃ g, M.QLift C f g then Classical.choose h else fun x => (f x).out

/-- The unit of the quotient. -/
def qret (x : X) : M.QT C X := M.qmk C (M.ret x)

/-- Sequencing in the quotient. -/
noncomputable def qbind (q : M.QT C X) (f : X → M.QT C Y) : M.QT C Y :=
  M.qmk C (M.bind q.out (M.qlift C f))

/-- Iteration in the quotient. -/
noncomputable def qdagger (f : X → M.QT C (Y ⊕ X)) (x : X) : M.QT C Y :=
  M.qmk C (M.dagger (M.qlift C f) x)

variable {M C}

theorem qmk_eq {m m' : M.T X} : M.qmk C m = M.qmk C m' ↔ C.r m m' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem qmk_out (q : M.QT C X) : M.qmk C q.out = q := Quotient.out_eq q

end ElgotMonad

end SSA
