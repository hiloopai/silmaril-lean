module

public import Silmaril.Logic.Halting.Institution.Defs
public import Silmaril.Logic.Institution.Hets.LogicGraph

@[expose] public section

namespace Silmaril.Logic.Halting

open CategoryTheory Silmaril.Logic.Institution

universe u

@[simp] theorem Transport.coHom_id (F : ModelFamily.{u}) :
    (Transport.id F).coHom = Inst.CoHom.id F.institution := by
  apply Inst.CoHom.ext rfl
  simp only [eqToHom_refl, Category.comp_id]

@[simp] theorem Transport.coHom_comp {F G K : ModelFamily.{u}} (f : Transport F G) (g : Transport G K) :
    (f.comp g).coHom = f.coHom.comp g.coHom := by
  apply Inst.CoHom.ext rfl
  simp only [eqToHom_refl, Category.comp_id]

/-- Native halting institutions and their witness-backed translations form a
comorphism-indexed diagram. -/
def indexed : ModelFamily.{u} ⥤ CoIns.{u + 1, u, u, 0, 0} where
  obj F := F.institution
  map f := Transport.coHom f
  map_id := Transport.coHom_id
  map_comp := Transport.coHom_comp

/-- The Hets view of the diagram. An edge is a supplied semantic transport. -/
def logicGraph : LogicGraph.{u + 1, u, u + 1, u, u, 0, 0} := IndexedCoInst.toLogicGraph indexed

/-- The Grothendieck institution of the computation-model diagram. -/
def flatInstitution : Inst.{u + 1, u, u, 0, 0} := IndexedCoInst.flatInst indexed

/-- A flattened signature consists of a model family and an assignment of
problem names in that family. -/
abbrev flatSignature (F : ModelFamily.{u}) (S : F.Signature) : flatInstitution.Sign :=
  IndexedCoInst.mkSig indexed F S

/-- First transport to the target family and then rename problems in that family. -/
def flatMap {F G : ModelFamily.{u}} {S : F.Signature} {T : G.Signature} (f : Transport F G)
    (σ : f.signatureFunctor.obj S ⟶ T) : flatSignature F S ⟶ flatSignature G T :=
  ⟨f, σ⟩

@[simp] theorem flatMap_id (F : ModelFamily.{u}) (S : F.Signature) :
    flatMap (Transport.id F) (𝟙 S) = 𝟙 (flatSignature F S) := rfl

/-- Push the first fiber map through the second base transport before composing
it with the second fiber map. -/
theorem flatMap_comp {F G K : ModelFamily.{u}} {S : F.Signature} {T : G.Signature}
    {U : K.Signature} (f : Transport F G) (g : Transport G K)
    (σ : f.signatureFunctor.obj S ⟶ T) (τ : g.signatureFunctor.obj T ⟶ U) :
    flatMap f σ ≫ flatMap g τ = flatMap (f.comp g) (g.signatureFunctor.map σ ≫ τ) := by
  apply Grothendieck.ext _ _ rfl
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- Along a flattened morphism the fiber renames the sentence and the base
transport reduces the target model. -/
theorem flat_satisfaction {F G : ModelFamily.{u}} {S : F.Signature} {T : G.Signature}
    (f : Transport F G) (σ : f.signatureFunctor.obj S ⟶ T) (M : G.Model) (φ : Sentence S.left) :
    (G.room T).Sat (Discrete.mk M) (φ.map σ.left) ↔
      (F.room S).Sat (Discrete.mk (f.reduct M)) φ :=
  (flatInstitution.I.map (flatMap f σ)).sat (Discrete.mk M) φ

end Silmaril.Logic.Halting
