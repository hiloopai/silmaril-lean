module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes

/-! # Type jobs at their original position in a mixed schedule -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Whole
open Elaboration Reconstruction.Whole

/-- Keep the expression profile supplied by the caller. Only datatype
installations are covered by this declaration contract. -/
def profile (P : Adapter.Prepared) (E : Reconstruction.Whole.Profile) : Reconstruction.Whole.Profile :=
  ⟨E.forms, Datatypes.contract P⟩

def alignment (P : Adapter.Prepared) {E} (A : Alignment E) : Alignment (profile P E) :=
  ⟨A.code, A.ok, Datatypes.law P⟩

def isGroup : Job → Bool
  | .install _ ⟨_, .types _⟩ _ => true
  | _ => false

/-- Local inversion takes place in the lexical scope of this job.
Other installations and arbitrary equations can coexist in the schedule. -/
def Owns (P : Adapter.Prepared) (r : Rules) : Job → Prop
  | .install s d p =>
    ∀ w v : World, w.rules = some r → Reconstruction.Authorized w v s d p →
      Adapter.Declaration P w.frame s d p v.frame
  | _ => False

end Silmaril.Logic.Lem.Datatype.Source.Whole
