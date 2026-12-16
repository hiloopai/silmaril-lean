module

public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/FreydMap.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# Maps of Freyd categories and of indexed Freyd categories
(notes/concurrent/bridge.md 2.3, Morphisms, (Mo1))

Over one category `V` of values.

* `IndexedFreyd.Map K K'`: a family of functions `K.Hom Δ A → K'.Hom Δ A` that keeps reindexing,
  pure maps, sequencing and case analysis.  It keeps `abort` (`IndexedFreyd.Map.fwd_abort`).
  An isomorphism (`IndexedFreyd.Equiv`) is one (`IndexedFreyd.Equiv.toMap`).
* `Freyd.Map F F'`: a family of functions `F.Hom A B → F'.Hom A B` that keeps `J`, composition,
  the action and copairing.
* `Freyd.Map.toIndexed`: a map of Freyd categories is a map of their indexed Freyd categories.
* `Freyd.Map.toIndexed_iter`: if it keeps `†`, the map of the indexed ones keeps `iter`.

Nothing is said of an inverse.
-/

@[expose] public section

universe w'' w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- A map of indexed Freyd categories over `V`: functions between the sets of computations that
keep reindexing, pure maps, sequencing and case analysis. -/
structure IndexedFreyd.Map (K : IndexedFreyd.{w} V) (K' : IndexedFreyd.{w'} V) where
  /-- the map on computations -/
  fwd {Δ A : V} : K.Hom Δ A → K'.Hom Δ A
  /-- it keeps reindexing -/
  fwd_reidx {Δ' Δ A : V} (u : Δ' ⟶ Δ) (f : K.Hom Δ A) : fwd (K.reidx u f) = K'.reidx u (fwd f)
  /-- it keeps pure maps -/
  fwd_pure {Δ A : V} (v : Δ ⟶ A) : fwd (K.pure v) = K'.pure v
  /-- it keeps sequencing -/
  fwd_bind {Δ A B : V} (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) :
    fwd (K.bind f g) = K'.bind (fwd f) (fwd g)
  /-- it keeps case analysis -/
  fwd_case {Δ A B C : V} (g₁ : K.Hom (Δ ⊗ A) C) (g₂ : K.Hom (Δ ⊗ B) C) :
    fwd (K.case g₁ g₂) = K'.case (fwd g₁) (fwd g₂)

namespace IndexedFreyd

variable {K : IndexedFreyd.{w} V} {K' : IndexedFreyd.{w'} V} {K'' : IndexedFreyd.{w''} V}

/-- A map of indexed Freyd categories keeps `abort`. -/
theorem Map.fwd_abort (m : K.Map K') {Δ C : V} :
    m.fwd (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K'.abort :=
  K'.abort_ext _ _

/-- The identity map. -/
def Map.id (K : IndexedFreyd.{w} V) : K.Map K where
  fwd f := f
  fwd_reidx _ _ := rfl
  fwd_pure _ := rfl
  fwd_bind _ _ := rfl
  fwd_case _ _ := rfl

/-- Maps compose. -/
def Map.comp (m : K.Map K') (n : K'.Map K'') : K.Map K'' where
  fwd f := n.fwd (m.fwd f)
  fwd_reidx u f := by rw [m.fwd_reidx, n.fwd_reidx]
  fwd_pure v := by rw [m.fwd_pure, n.fwd_pure]
  fwd_bind f g := by rw [m.fwd_bind, n.fwd_bind]
  fwd_case g₁ g₂ := by rw [m.fwd_case, n.fwd_case]

/-- An isomorphism of indexed Freyd categories is a map. -/
def Equiv.toMap (e : K.Equiv K') : K.Map K' where
  fwd := e.fwd
  fwd_reidx := e.fwd_reidx
  fwd_pure := e.fwd_pure
  fwd_bind := e.fwd_bind
  fwd_case := e.fwd_case

@[simp] theorem Equiv.toMap_fwd (e : K.Equiv K') {Δ A : V} (f : K.Hom Δ A) :
    e.toMap.fwd f = e.fwd f := rfl

end IndexedFreyd

/-- A map of Freyd categories over `V`: functions between the sets of computations that keep
`J`, composition, the action and copairing. -/
structure Freyd.Map (F : Freyd.{w} V) (F' : Freyd.{w'} V) where
  /-- the map on computations -/
  fwd {A B : V} : F.Hom A B → F'.Hom A B
  /-- it keeps the pure maps -/
  fwd_J {A B : V} (u : A ⟶ B) : fwd (F.J u) = F'.J u
  /-- it keeps composition -/
  fwd_comp {A B C : V} (f : F.Hom A B) (g : F.Hom B C) :
    fwd (F.comp f g) = F'.comp (fwd f) (fwd g)
  /-- it keeps the action -/
  fwd_act (Δ : V) {A B : V} (f : F.Hom A B) : fwd (F.act Δ f) = F'.act Δ (fwd f)
  /-- it keeps copairing -/
  fwd_copair {A B C : V} (f : F.Hom A C) (g : F.Hom B C) :
    fwd (F.copair f g) = F'.copair (fwd f) (fwd g)

namespace Freyd.Map

variable {F : Freyd.{w} V} {F' : Freyd.{w'} V}

theorem fwd_J_comp (m : F.Map F') {Δ' Δ A : V} (u : Δ' ⟶ Δ) (f : F.Hom Δ A) :
    m.fwd (F.comp (F.J u) f) = F'.comp (F'.J u) (m.fwd f) := by
  rw [m.fwd_comp, m.fwd_J]

theorem fwd_bind (m : F.Map F') {Δ A B : V} (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B) :
    m.fwd (F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) g)) =
      F'.comp (F'.J (lift (𝟙 Δ) (𝟙 Δ))) (F'.comp (F'.act Δ (m.fwd f)) (m.fwd g)) := by
  rw [m.fwd_comp, m.fwd_comp, m.fwd_J, m.fwd_act]

theorem fwd_case (m : F.Map F') {Δ A B C : V} (g₁ : F.Hom (Δ ⊗ A) C) (g₂ : F.Hom (Δ ⊗ B) C) :
    m.fwd (F.comp (F.J (Distributive.distl Δ A B)) (F.copair g₁ g₂)) =
      F'.comp (F'.J (Distributive.distl Δ A B)) (F'.copair (m.fwd g₁) (m.fwd g₂)) := by
  rw [m.fwd_comp, m.fwd_J, m.fwd_copair]

/-- **A map of Freyd categories is a map of their indexed Freyd categories.** -/
def toIndexed (m : F.Map F') : F.toIndexed.Map F'.toIndexed where
  fwd {Δ A} (f : F.Hom Δ A) := (m.fwd f : F'.Hom Δ A)
  fwd_reidx u f := m.fwd_J_comp u f
  fwd_pure v := m.fwd_J v
  fwd_bind f g := m.fwd_bind f g
  fwd_case g₁ g₂ := m.fwd_case g₁ g₂

@[simp] theorem toIndexed_fwd (m : F.Map F') {Δ A : V} (f : F.Hom Δ A) :
    m.toIndexed.fwd f = m.fwd f := rfl

end Freyd.Map

open Distributive in
/-- **A map of Freyd categories that keeps `†` keeps iteration in a context**, as a map of the
indexed Elgot Freyd categories. -/
theorem Freyd.Map.toIndexed_iter {F : ElgotFreyd.{w} V} {F' : ElgotFreyd.{w'} V}
    (m : F.toFreyd.Map F'.toFreyd)
    (hd : ∀ {A B : V} (f : F.Hom A (B ⊕ₒ A)), m.fwd (F.dagger f) = F'.dagger (m.fwd f))
    {Δ A B : V} (g : F.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    m.toIndexed.fwd (F.toIndexed.iter g) = F'.toIndexed.iter (m.toIndexed.fwd g) := by
  have h : m.fwd (F.hat g) = F'.hat (m.fwd g) := by
    rw [F.hat_eq, F'.hat_eq, m.fwd_comp, m.fwd_comp, m.fwd_J, m.fwd_act, m.fwd_J]
  exact (hd (F.hat g)).trans (congrArg F'.dagger h)

end SSA
