module

public import Silmaril.Logic.Halting.Institution.Defs
public import Silmaril.Logic.Institution.Hets.LogicGraph

@[expose] public section

namespace Silmaril.Logic.Halting

open CategoryTheory Silmaril.Logic.Institution

@[simp] theorem Transport.coHom_id (F : ModelFamily) :
    (Transport.id F).coHom = Inst.CoHom.id F.institution := by
  apply Inst.CoHom.ext rfl
  simp only [eqToHom_refl, Category.comp_id]

@[simp] theorem Transport.coHom_comp {F G K : ModelFamily} (f : Transport F G) (g : Transport G K) :
    (f.comp g).coHom = f.coHom.comp g.coHom := by
  apply Inst.CoHom.ext rfl
  simp only [eqToHom_refl, Category.comp_id]

/-- Native halting institutions and their witness-backed translations form a
comorphism-indexed diagram. -/
def indexed : ModelFamily ⥤ CoIns.{1, 0, 0, 0, 0} where
  obj F := F.institution
  map f := Transport.coHom f
  map_id := Transport.coHom_id
  map_comp := Transport.coHom_comp

/-- The Hets view of the diagram. An edge is a supplied semantic transport. -/
def logicGraph : LogicGraph.{1, 0, 1, 0, 0, 0, 0} := IndexedCoInst.toLogicGraph indexed

/-- The Grothendieck institution of the computation-model diagram. -/
def flatInstitution : Inst.{1, 0, 0, 0, 0} := IndexedCoInst.flatInst indexed

/-- A flattened signature consists of a model family and an assignment of
problem names in that family. -/
abbrev flatSignature (F : ModelFamily) (S : F.Signature) : flatInstitution.Sign :=
  IndexedCoInst.mkSig indexed F S

/-- First transport to the target family and then rename problems in that family. -/
def flatMap {F G : ModelFamily} {S : F.Signature} {T : G.Signature} (f : Transport F G)
    (σ : f.signatureFunctor.obj S ⟶ T) : flatSignature F S ⟶ flatSignature G T :=
  ⟨f, σ⟩

/-- Along a flattened morphism the fiber renames the sentence and the base
transport reduces the target model. -/
theorem flat_satisfaction {F G : ModelFamily} {S : F.Signature} {T : G.Signature}
    (f : Transport F G) (σ : f.signatureFunctor.obj S ⟶ T) (M : G.Model) (φ : Sentence S.left) :
    (G.room T).Sat (Discrete.mk M) (φ.map σ.left) ↔
      (F.room S).Sat (Discrete.mk (f.reduct M)) φ :=
  (flatInstitution.I.map (flatMap f σ)).sat (Discrete.mk M) φ

end Silmaril.Logic.Halting
