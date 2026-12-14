module

public import Silmaril.Calculi.Forth.TypedInstitution.Thms
public import Silmaril.Calculi.Forth.Typed.Model
public import Mathlib.CategoryTheory.Category.KleisliCat

/-! Typed categorical semantics. A fold descends to code arrows when it
respects the category operations and is independent of the expansion chosen. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Typed

variable {T : Type} {X : Signature T} {i j o : Shape T}
variable {C : Type*} [Category* C]

/-- A categorical algebra for the repository's existing finite expansion fold. -/
structure Interpretation (X : Signature T) (C : Type*) [Category* C] where
  obj : Shape T → C
  alg : Algebra X.spec (fun i o => obj i ⟶ obj o)
  skip : ∀ i, alg.skip i = 𝟙 (obj i)
  seq : ∀ {i j o} (a : obj i ⟶ obj j) (b : obj j ⟶ obj o), alg.seq a b = a ≫ b
  coherent : ∀ {ws i o} (p q : Finite X.spec X.bodies ws i o), p.fold alg = q.fold alg

/-- Choosing an expansion has no observable effect for a coherent algebra. -/
noncomputable def Arrow.expansion (a : Arrow .finite X i o) : Finite X.spec X.bodies a.code i o :=
  Classical.choice (a.expands rfl)

namespace Interpretation

variable (F : Interpretation X C)

noncomputable def eval (a : Arrow .finite X i o) : F.obj i ⟶ F.obj o :=
  a.expansion.fold F.alg

theorem eval_eq_fold (a : Arrow .finite X i o) (p : Finite X.spec X.bodies a.code i o) :
    F.eval a = p.fold F.alg :=
  F.coherent a.expansion p

noncomputable def semantics : Programs .finite X ⥤ C where
  obj p := F.obj p.shape
  map := F.eval
  map_id p := (F.eval_eq_fold (Arrow.skip p.shape) .skip).trans (F.skip _)
  map_comp a b := (F.eval_eq_fold (Arrow.seq a b) (.seq a.expansion b.expansion)).trans (F.seq _ _)

end Interpretation

variable {m : Type → Type*} [Monad m] (test : X.alphabet.Atom → Bool) (h : Handler X.spec m)

/-- This law is substantial for primitives whose action depends on the profile. -/
def Coherent : Prop :=
  ∀ {ws i o} (p q : Finite X.spec X.bodies ws i o), p.denote test h = q.denote test h

/-- Ordinary monadic folds require no iteration operation. -/
def monadic [LawfulMonad m] (ok : Coherent test h) : Interpretation X (KleisliCat m) where
  obj i := KleisliCat.mk m (Stack X.spec i)
  alg := Typed.kleisli test h
  skip _ := rfl
  seq _ _ := rfl
  coherent := ok

end Silmaril.Calculi.Forth.TypedInstitution
