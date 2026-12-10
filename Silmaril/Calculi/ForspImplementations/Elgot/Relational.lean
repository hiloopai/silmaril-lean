module

public import Silmaril.Calculi.ForspImplementations.Elgot.Thms
public import Silmaril.Calculi.ForspElgot.Relational.Defs

/-! # Direct image of finite terminal observations, including faults -/

@[expose] public section
namespace Silmaril.Calculi.Forsp

open ForspElgot

def Model.elgot (A : Model) : Interpretation A.types SetM :=
  ⟨A.rules, relational A.spec⟩

theorem LawfulImplementation.model_elgot (I : LawfulImplementation) :
    I.model.elgot = I.portableElgot SetM := by
  unfold Model.elgot LawfulImplementation.portableElgot
  congr 1; funext p st
  exact Set.ext (fun _ => eq_comm)

namespace Model.Hom

variable {A B : Model} (f : Hom A B)

/-- The two directions of the relational arrow give equality of reply sets. -/
theorem elgot_commutes : f.map.CommutesM A.elgot.handler B.elgot.handler := by
  intro p st
  exact Set.ext (fun _ => ⟨f.lifts p st _, fun ⟨_, hu, he⟩ => he ▸ f.preserves p st _ hu⟩)

theorem elgot_config (c : A.types.Config) :
    (B.elgot.config (f.map.config c)).run = f.map.outcome '' (A.elgot.config c).run :=
  f.respects.elgot_config f.elgot_commutes c

theorem elgot_expression (b : A.types.Value) (st : A.types.Store) :
    (B.elgot.eval (f.map.obj b) (f.map.store st)).run =
      f.map.valueObservation '' (A.elgot.eval b st).run :=
  f.respects.elgot_expression f.elgot_commutes b st

end Model.Hom
end Silmaril.Calculi.Forsp
