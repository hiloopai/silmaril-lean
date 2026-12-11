module

public import Mathlib.CategoryTheory.Category.KleisliCat
public import Silmaril.Calculi.ForspCategory.Category.Thms
public import Silmaril.Calculi.ForspElgot.Thms

/-! # Interpreting the Forsp program category by Kleisli arrows -/

@[expose] public section
namespace Silmaril.Calculi.ForspElgot

open CategoryTheory Forsp Elgot
open ForspCategory (Program Programs)

universe u v

/-- Keep the data types and interpret the effects of each Kleisli arrow. -/
def IterHom.kleisli {m : Type → Type u} {n : Type → Type v}
    [Monad m] [LawfulMonad m] [Iterate m] [Monad n] [LawfulMonad n] [Iterate n]
    (φ : IterHom m n) : KleisliCat m ⥤ KleisliCat n where
  obj X := KleisliCat.mk n X
  map f x := φ.map (f x)
  map_id _ := funext φ.map_pure
  map_comp f g := funext fun x => φ.map_bind (f x) g

namespace Interpretation

/-- Include exceptional states in the carrier. An arrow which receives
one returns it unchanged without consulting its primitive handler. -/
abbrev carrier (A : Carriers) (m : Type → Type u) : KleisliCat m :=
  KleisliCat.mk m (Outcome A.S A.E A.K A.W)

variable {A : Carriers} [DecidableEq A.S] [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]
variable {m : Type → Type u} [Monad m] [Iterate m]
variable (I : Interpretation A m)

def arrow (f : Program I.rules.quote A.D A.P) : carrier A m ⟶ carrier A m :=
  after (code I.rules I.handler f.body)

variable [LawfulMonad m] [LawfulElgotMonad m]

theorem arrow_skip : I.arrow .skip = 𝟙 (carrier A m) := by
  funext r
  cases r with
  | ok st => exact code_nil I.rules I.handler st
  | error _ => rfl

theorem arrow_seq (f g : Program I.rules.quote A.D A.P) :
    I.arrow (f.seq g) = I.arrow f ≫ I.arrow g := by
  funext r
  cases r with
  | ok st => exact code_append I.rules I.handler f.property g.val st
  | error e => exact (pure_bind (.error e) (I.arrow g)).symm

/-- The same functor construction interprets open trees, sets of outcomes
and other lawful complete Elgot targets. -/
def semantics : Programs I.rules.quote A.D A.P ⥤ KleisliCat m :=
  Programs.interpret (carrier A m) I.arrow I.arrow_skip I.arrow_seq

end Interpretation
end Silmaril.Calculi.ForspElgot
