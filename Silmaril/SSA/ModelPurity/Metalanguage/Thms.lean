module

public import Silmaril.SSA.ModelPurity.Metalanguage.Defs
import Silmaril.Proofs.SSA.ModelPurity.Metalanguage.Sound
import Silmaril.Proofs.SSA.ModelPurity.Metalanguage.Derived

/-!
# Soundness for Moggi's do-notation with sums

This proves the metalanguage assertion of Neel Krishnaswami's *SSA v2*,
`notes/proofs.md` §§0.4 and 10(3), for the first-order language in `Defs`.
-/

public section

universe u v

namespace Silmaril.SSA.ModelPurity.Metalanguage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {T : StrongMonad V} {S : Sig} (I : Interp S T)
variable {Γ Δ A B : Ty S.Base} {H : Equations S}

namespace Interp

/-- Substitution below a binder is the product with the identity. -/
theorem eval_keep (u : Tm S Γ Δ) (A : Ty S.Base) :
    I.eval (u.keep A) = I.eval u ▷ I.obj A :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_keep I u A

/-- Changing only the last variable acts on the right factor of the product. -/
theorem eval_mapLast (Γ : Ty S.Base) (v : Tm S A B) :
    I.eval (v.mapLast Γ) = I.obj Γ ◁ I.eval v :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_mapLast I Γ v

/-- Any interpretation satisfying the generating equations satisfies every derivation. -/
theorem sound_of_validates (h : I.Validates H) {f g : Tm S Γ A} (d : Derives H f g) :
    I.eval f = I.eval g :=
  Proofs.SSA.ModelPurity.Metalanguage.sound I h d

/-- The first-order computational metalanguage with finite sums is sound for
every strong monad on a cartesian distributive base. -/
theorem sound {f g : Tm S Γ A} (d : Eqv f g) : I.eval f = I.eval g :=
  I.sound_of_validates (fun h => False.elim h) d

/-- Returning the context itself gives the monad unit. -/
theorem eval_unit (A : Ty S.Base) :
    I.eval (.ret (.id (Γ := A))) = T.unit (I.obj A) :=
  (T.unit_eq_ret _).symm

/-- Sequencing without retaining the context gives Kleisli composition. -/
theorem eval_kleisli (f : Tm S Γ (.comp A)) (g : Tm S A (.comp B)) :
    I.eval (f.kleisli g) = I.eval f ≫ T.ext (I.eval g) :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_kleisli I f g

/-- Mapping a function over a computation gives the functor action. -/
theorem eval_map (f : Tm S A B) :
    I.eval f.map = T.map (I.eval f) :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_map I f

/-- Flattening nested computations gives the monad multiplication. -/
theorem eval_join (A : Ty S.Base) :
    I.eval (.join A) = T.μ.app (I.obj A) :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_join I A

/-- Carrying a parameter gives the action in the Kleisli Freyd category. -/
theorem eval_carry (Γ : Ty S.Base) (f : Tm S A (.comp B)) :
    I.eval (f.carry Γ) = I.obj Γ ◁ I.eval f ≫ T.str (I.obj Γ) (I.obj B) :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_carry I Γ f

/-- Carrying a parameter through an input computation gives the specified strength. -/
theorem eval_strength (Γ A : Ty S.Base) :
    I.eval (.strength Γ A) = T.str (I.obj Γ) (I.obj A) :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_strength I Γ A

end Interp

namespace Derives

variable {C D : Ty S.Base}

/-- To prove an equation in a sum context, check both injections. -/
theorem sum_ext {f g : Tm S (.prod Γ (.sum A B)) C}
    (hl : Derives H (.seq (.mapLast Γ .inl) f) (.seq (.mapLast Γ .inl) g))
    (hr : Derives H (.seq (.mapLast Γ .inr) f) (.seq (.mapLast Γ .inr) g)) :
    Derives H f g :=
  (sum_eta f).symm.trans ((branches hl hr).trans (sum_eta g))

/-- Substitute in both components of a product. -/
theorem seq_pair (u : Tm S Γ Δ) (f : Tm S Δ A) (g : Tm S Δ B) :
    Derives H (.seq u (.pair f g)) (.pair (.seq u f) (.seq u g)) :=
  Proofs.SSA.ModelPurity.Metalanguage.seq_pair u f g

/-- A left injection substitutes its payload into the left branch. -/
theorem split_inl (v : Tm S Γ A) (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) :
    Derives H (.split (.seq v .inl) l r) (.seq (.pair .id v) l) :=
  Proofs.SSA.ModelPurity.Metalanguage.split_inl v l r

/-- A right injection substitutes its payload into the right branch. -/
theorem split_inr (v : Tm S Γ B) (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) :
    Derives H (.split (.seq v .inr) l r) (.seq (.pair .id v) r) :=
  Proofs.SSA.ModelPurity.Metalanguage.split_inr v l r

/-- Change the shared context under both branch binders. -/
theorem keep_branches (u : Tm S Γ Δ) (l : Tm S (.prod Δ A) C) (r : Tm S (.prod Δ B) C) :
    Derives H (.seq (u.keep (.sum A B)) (.branches l r))
      (.branches (.seq (u.keep A) l) (.seq (u.keep B) r)) :=
  Proofs.SSA.ModelPurity.Metalanguage.keep_branches u l r

/-- Substitution into a case acts on the scrutinee and both branches. -/
theorem seq_split (u : Tm S Γ Δ) (s : Tm S Δ (.sum A B))
    (l : Tm S (.prod Δ A) C) (r : Tm S (.prod Δ B) C) :
    Derives H (.seq u (.split s l r))
      (.split (.seq u s) (.seq (u.keep A) l) (.seq (u.keep B) r)) :=
  Proofs.SSA.ModelPurity.Metalanguage.seq_split u s l r

/-- Distribute a continuation that may use the sum variable as well as the result. -/
theorem branches_bind (l : Tm S (.prod Γ A) (.comp C)) (r : Tm S (.prod Γ B) (.comp C))
    (k : Tm S (.prod (.prod Γ (.sum A B)) C) (.comp D)) :
    Derives H (.bind (.branches l r) k)
      (.branches (.bind l (.seq (.keep (.mapLast Γ .inl) C) k))
        (.bind r (.seq (.keep (.mapLast Γ .inr) C) k))) :=
  Proofs.SSA.ModelPurity.Metalanguage.branches_bind l r k

/-- Distribute a continuation that does not use the sum variable. -/
theorem branches_bind_wk (l : Tm S (.prod Γ A) (.comp C)) (r : Tm S (.prod Γ B) (.comp C))
    (k : Tm S (.prod Γ C) (.comp D)) :
    Derives H (.bind (.branches l r) (.seq (.keep .fst C) k))
      (.branches (.bind l (.seq (.keep .fst C) k)) (.bind r (.seq (.keep .fst C) k))) :=
  Proofs.SSA.ModelPurity.Metalanguage.branches_bind_wk l r k

/-- Move a continuation inside a case, weakening it by each branch payload. -/
theorem split_bind (s : Tm S Γ (.sum A B)) (l : Tm S (.prod Γ A) (.comp C))
    (r : Tm S (.prod Γ B) (.comp C)) (k : Tm S (.prod Γ C) (.comp D)) :
    Derives H (.bind (.split s l r) k)
      (.split s (.bind l (.seq (.keep .fst C) k)) (.bind r (.seq (.keep .fst C) k))) :=
  Proofs.SSA.ModelPurity.Metalanguage.split_bind s l r k

/-- Postcompose a case by postcomposing its branches. -/
theorem branches_seq (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) (k : Tm S C D) :
    Derives H (.seq (.branches l r) k) (.branches (.seq l k) (.seq r k)) :=
  Proofs.SSA.ModelPurity.Metalanguage.branches_seq l r k

/-- An empty scrutinee entails every equation in its context. -/
theorem zero_ext (z : Tm S Γ .zero) (f g : Tm S Γ A) : Derives H f g :=
  Proofs.SSA.ModelPurity.Metalanguage.zero_ext z f g

end Derives

end Silmaril.SSA.ModelPurity.Metalanguage
