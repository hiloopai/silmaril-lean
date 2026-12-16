module

public import Silmaril.SSA.Krishnaswami.Model.KleisliModel.Thms

/-!
# Every monad on Set has a unique strength

The existence proof complements Neel Krishnaswami's pointwise uniqueness
theorem `SSA.KleisliModel.strength_apply` from `notes/proofs.md` §8.10.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.SetAlgebras

open CategoryTheory MonoidalCategory
open _root_.SSA (StrongMonad)
open _root_.SSA.TypeMonad

universe u
variable (T : CategoryTheory.Monad (Type u))

/-- Tensor with a fixed parameter by applying the functor to pairing. -/
def pairWith (Δ X : Type u) : Δ ⊗ T.obj X ⟶ T.obj (Δ ⊗ X) :=
  ↾fun p => fmap T (fun x => (p.1, x)) p.2

/-- Equip a monad on types with its canonical left tensorial strength. -/
def strong : StrongMonad (Type u) where
  toMonad := T
  str := pairWith T
  str_naturality u f := by
    ext ⟨d, t⟩
    change fmap T (fun x => (u d, x)) (fmap T f t) = fmap T (u ⊗ₘ f) (fmap T (fun x => (d, x)) t)
    rw [fmap_fmap, fmap_fmap]; rfl
  str_leftUnitor X := by
    ext ⟨d, t⟩
    change fmap T Prod.snd (fmap T (fun x => (d, x)) t) = t
    rw [fmap_fmap]; exact fmap_id T _
  str_associator A B X := by
    ext ⟨⟨a, b⟩, t⟩
    change fmap T (α_ A B X).hom (fmap T (fun x => ((a, b), x)) t) =
      fmap T (fun y => (a, y)) (fmap T (fun x => (b, x)) t)
    rw [fmap_fmap, fmap_fmap]; rfl
  str_eta Δ X := by
    ext ⟨d, x⟩
    exact fmap_eta T (fun a => (d, a)) x
  str_mu Δ X := by
    ext ⟨d, t⟩
    change fmap T (fun x => (d, x)) (mu T X t) =
      mu T _ (fmap T (pairWith T Δ X) (fmap T (fun y => (d, y)) t))
    rw [fmap_mu, fmap_fmap]; rfl

theorem strong_unique (S : StrongMonad (Type u)) : S = strong S.toMonad := by
  have h : S.str = pairWith S.toMonad := by
    funext Δ X; ext ⟨d, t⟩; exact _root_.SSA.KleisliModel.strength_apply S d t
  rcases S with ⟨t, s, _⟩; change s = pairWith t at h; subst s; rfl

/-- Existence and uniqueness over the specified underlying monad. -/
theorem existsUnique_strength : ∃! S : StrongMonad (Type u), S.toMonad = T :=
  ⟨strong T, rfl, fun S h => (strong_unique S).trans (congrArg strong h)⟩

end Silmaril.SSA.StrongIndexed.SetAlgebras
