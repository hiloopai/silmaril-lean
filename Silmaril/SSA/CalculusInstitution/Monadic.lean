module

public import Silmaril.SSA.CalculusInstitution.Freyd
public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Thms

/-! # Restriction to the Kleisli interpretations of strong Elgot monads -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe v u d

structure MonadWorld where
  V : Type u
  [cat : Category.{v} V]
  [cart : CartesianMonoidalCategory V]
  [dist : Distributive V]
  T : StrongElgotMonad V

attribute [instance] MonadWorld.cat MonadWorld.cart MonadWorld.dist

def MonadWorld.world (W : MonadWorld.{v, u}) : World.{v, v, u} :=
  ⟨W.V, W.T.toIndexedElgotFreyd⟩

namespace Freyd.Fragment

variable {L : Language.{1, 0, 0} Sig} (F : Freyd.Fragment.{v, v, u, d} L)

def monadic : Semantics L := F.inFamily MonadWorld.world

/-- Keep sentences, send each monadic model back to its indexed Freyd model. -/
def kleisli : Inst.CoHom F.categorical.inst F.monadic.inst :=
  F.reindex id MonadWorld.world

/-- Arbitrary premises transfer from all Freyd models to all monadic models. -/
theorem entails_monadic {S : Sig} {Γ : Set (Sentence L S)} {p : Sentence L S}
    (h : (F.categorical.room S).Entails Γ p) : (F.monadic.room S).Entails Γ p :=
  fun M hm => h ((F.kleisli.ρ.app S).mod.obj M) hm

end Freyd.Fragment

/-- The monadic interpretation evaluates a loop using the parameterized dagger
of Krishnaswami's strong Elgot monad. -/
theorem monadic_loop (W : MonadWorld.{v, u}) {S : Sig} (I : Interp S W.T.toIndexedElgotFreyd)
    {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    (Freyd.iter .imp).monadic.eval (S := S) ⟨⟨W, I⟩⟩ (a := (Γ, B)) (.iter a b) =
      W.T.bind (I.interp a) (W.T.dagger (W.T.hat (I.interp b))) := rfl

end Silmaril.SSA.CalculusInstitution
