module

public import Silmaril.SSA.CalculusInstitution.EnrichedKleisli
import Silmaril.Proofs.SSA.CalculusInstitution.SetFragments

/-! # Conservative embeddings in EEC† over types -/

@[expose] public section

noncomputable section

namespace Silmaril.SSA.CalculusInstitution.Enriched

open CategoryTheory Opposite _root_.SSA Silmaril.Logic.Institution

universe u v w w'

variable {S R : Sig}

/-- Transport along an isomorphism of computation homs commutes with reduct. -/
theorem restrict_map {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
    (e : K.toIndexedFreyd.Equiv K'.toIndexedFreyd) (f : SigMap S R) (I : Interp R K) :
    (Freyd.restrict f I).map e = Freyd.restrict f (I.map e) :=
  Freyd.interp_ext rfl (fun _ => HEq.rfl) fun x =>
    (e.fwd_heq ((Freyd.restrict_ty f I _).trans (congrArg I.ty (f.esrc x)))
      ((Freyd.restrict_ty f I _).trans (congrArg I.ty (f.etrg x)))
      (Freyd.restrict_eop f I x)).trans (Freyd.restrict_eop f (I.map e) x).symm

variable (T : StrongElgotMonad (Type u)) (f : SigMap S R)
  (I : EEC.Interp R (KleisliModel.elgotModel T))

theorem restrict_setDirect :
    KleisliModel.directInterp T (restrict f I) = Freyd.restrict f (KleisliModel.directInterp T I) :=
  (congrArg (·.map (KleisliModel.kdEquivElgot T)) (restrict_direct f I)).trans
    (restrict_map _ f I.toD)

theorem restrict_setLabel :
    KleisliModel.labelInterp T (restrict f I) = Freyd.restrict f (KleisliModel.labelInterp T I) :=
  (congrArg (·.map (KleisliModel.klEquivElgot T)) (restrict_label f I)).trans
    (restrict_map _ f I.toL)

theorem setDirect_iff {ε : Eff} {Γ : Ctx R} {A : R.Ty} (a b : Tm R ε Γ A) :
    I.interpC a.E = I.interpC b.E ↔
      (KleisliModel.directInterp T I).interp a = (KleisliModel.directInterp T I).interp b :=
  (show _ ↔ _ from ⟨congrArg (KleisliModel.kdEquivElgot T).fwd,
    (KleisliModel.kdEquivElgot T).fwd_injective⟩).trans
    (eq_iff_of_heq (KleisliModel.interp_direct T I a) (KleisliModel.interp_direct T I b))

theorem setLabel_iff {Γ : Ctx R} {L : R.LTy} {P : R.CTy} (a b : LTm R Γ L P) :
    I.interpC a.toCmp = I.interpC b.toCmp ↔
      (KleisliModel.labelInterp T I).interpL a = (KleisliModel.labelInterp T I).interpL b :=
  Silmaril.Proofs.SSA.CalculusInstitution.Enriched.setLabel_iff T I a b

def setDirectModels : interpretations enrichedWorld.{u} ⟶ Freyd.interpretations setWorld.{u} where
  app _ := ↾fun m => ⟨m.1, KleisliModel.directInterp m.1.down m.2⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro m
    exact congrArg (Sigma.mk m.1) (restrict_setDirect m.1.down f.unop m.2)

def setLabelModels : interpretations enrichedWorld.{u} ⟶ Freyd.interpretations setWorld.{u} where
  app _ := ↾fun m => ⟨m.1, KleisliModel.labelInterp m.1.down m.2⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro m
    exact congrArg (Sigma.mk m.1) (restrict_setLabel m.1.down f.unop m.2)

def setDirect (ε : Eff) :
    Inst.CoHom ((Freyd.iter ε).inFamily setWorld.{u}).inst monadicCmp.{u}.inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨(EEC.ofCtx e.judgment.1, none, .F (EEC.ofTy e.judgment.2)), e.lhs.E, e.rhs.E⟩)
    (Functor.whiskerRight setDirectModels typeToCat)
    (fun _ m e => setDirect_iff m.as.1.down m.as.2 e.lhs e.rhs)

def setLabel : Inst.CoHom (Freyd.lab.inFamily setWorld.{u}).inst monadicCmp.{u}.inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨(EEC.ofCtx e.judgment.1, some (EEC.ofLTy e.judgment.2.1).toC,
      EEC.ofCTy e.judgment.2.2), e.lhs.toCmp, e.rhs.toCmp⟩)
    (Functor.whiskerRight setLabelModels typeToCat)
    (fun _ m e => setLabel_iff m.as.1.down m.as.2 e.lhs e.rhs)

theorem setDirect_expansive (ε : Eff) (S : Sig) :
    Corridor.ModelExpansive ((setDirect.{u} ε).ρ.app S) := by
  rintro ⟨b, J⟩
  exact ⟨⟨⟨b, expand b.down J⟩⟩,
    congrArg (fun x => Discrete.mk (Sigma.mk b x)) (expand_direct b.down J)⟩

theorem setLabel_expansive (S : Sig) :
    Corridor.ModelExpansive (setLabel.{u}.ρ.app S) := by
  rintro ⟨b, J⟩
  exact ⟨⟨⟨b, expand b.down J⟩⟩,
    congrArg (fun x => Discrete.mk (Sigma.mk b x)) (expand_label b.down J)⟩

end Silmaril.SSA.CalculusInstitution.Enriched
