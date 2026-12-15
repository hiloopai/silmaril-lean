module

public import Silmaril.SSA.CalculusInstitution.Fragments
public import Silmaril.SSA.CalculusInstitution.Monadic
public import Silmaril.SSA.Krishnaswami.Model.KleisliFragments.Thms

/-! # EEC† over strong Elgot monads on types -/

@[expose] public section

noncomputable section

namespace Silmaril.SSA.CalculusInstitution.Enriched

open CategoryTheory Opposite _root_.SSA Silmaril.Logic.Institution

universe u

/-- Lift the index to the same model universe as unrestricted EEC†. -/
abbrev SetMonad := ULift.{u+2} (StrongElgotMonad (Type u))

def enrichedWorld (b : SetMonad.{u}) : Model.{u, u+1} :=
  ⟨Type u, KleisliModel.elgotModel b.down⟩

def setWorld (b : SetMonad.{u}) : World.{u, u, u+1} :=
  ⟨Type u, b.down.toIndexedElgotFreyd⟩

/-- All EEC† interpretations in the Kleisli model, including those whose two
effect interpretations differ. -/
def monadicVal := val enrichedWorld.{u}
def monadicCmp := cmp enrichedWorld.{u}

def setModels : interpretations enrichedWorld.{u} ⟶ interpretations (id : Model.{u, u+1} → _) where
  app _ := ↾fun m => ⟨enrichedWorld m.1, m.2⟩
  naturality _ _ _ := rfl

def valueKleisli : Inst.CoHom allVal.{u, u+1}.inst monadicVal.{u}.inst :=
  Semantics.comorphism _ _ (fun _ => id) (Functor.whiskerRight setModels typeToCat)
    (fun _ _ _ => Iff.rfl)

def computationKleisli : Inst.CoHom allCmp.{u, u+1}.inst monadicCmp.{u}.inst :=
  Semantics.comorphism _ _ (fun _ => id) (Functor.whiskerRight setModels typeToCat)
    (fun _ _ _ => Iff.rfl)

variable (T : StrongElgotMonad (Type u)) {S : Sig}
  (I : Interp S T.toIndexedElgotFreyd)

/-- A common expansion assigning both effect operations the same Kleisli arrow. -/
def expand : EEC.Interp S (KleisliModel.elgotModel T) :=
  KleisliModel.interp T S I.base
    (fun p => retype (fun X Y : Type u => X ⟶ Y)
      (EEC.vty_ofTy _ _ _) (EEC.vty_ofTy _ _ _) (I.pop p))
    (fun e => retype T.toIndexedElgotFreyd.Hom
      (EEC.vty_ofTy _ _ _) (EEC.vty_ofTy _ _ _) (I.eop e))

theorem expand_direct : KleisliModel.directInterp T (expand T I) = I :=
  Freyd.interp_ext rfl
    (fun p => ((expand T I).toD_pop_heq p).symm.trans (cast_heq _ _))
    (fun e => (KleisliModel.directInterp_interp_eop T _ _ _ e).trans (cast_heq _ _))

theorem expand_label : KleisliModel.labelInterp T (expand T I) = I :=
  Freyd.interp_ext rfl
    (fun p => ((expand T I).toD_pop_heq p).symm.trans (cast_heq _ _))
    (fun e => (KleisliModel.labelInterp_interp_eop T _ _ _ e).trans (cast_heq _ _))

end Silmaril.SSA.CalculusInstitution.Enriched
