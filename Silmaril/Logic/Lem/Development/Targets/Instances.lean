module

public import Silmaril.Logic.Lem.Development.Targets.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Institution

/-! # Existing target institutions restricted by the development contract -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Silmaril.Inst (Comorphism)
open HOL4.FromLem.Family (Supply)

abbrev hol := (Target.plain ToHOL.lower).toInst

def toHOL : Comorphism institution hol := Target.lower ToHOL.lower

theorem hol_expansive : toHOL.ModelExpansive :=
  Target.expansive ToHOL.lower ToHOL.lower_modelExpansive

noncomputable abbrev hol4 (V : Supply) := (Target.plain (HOL4.FromLem.Family.lower V)).toInst

noncomputable def toHOL4 (V : Supply) : Comorphism institution (hol4 V) :=
  Target.lower (HOL4.FromLem.Family.lower V)

theorem hol4_expansive (V : Supply) : (toHOL4 V).ModelExpansive :=
  Target.expansive _ (HOL4.FromLem.Family.lower_modelExpansive V)

abbrev isabelle := (Target.plain ToIsabelle.comorphism).toInst

def toIsabelle : Comorphism institution isabelle := Target.lower ToIsabelle.comorphism

theorem isabelle_expansive : toIsabelle.ModelExpansive :=
  Target.expansive _ ToIsabelle.modelExpansive

variable (S : Signature) (ps : Set (Core.Sentence S.frag)) (q : Core.Sentence S.frag)

theorem hol_entails :
    (plain.room S).Entails ps q ↔
      (hol.I.obj S).Entails (ToHOL.sentence '' ps) (ToHOL.sentence q) :=
  Comorphism.entails_iff toHOL hol_expansive S ps q

theorem hol4_entails (V : HOL4.FromLem.Family.Supply) :
    (plain.room S).Entails ps q ↔ ((hol4 V).I.obj S).Entails
      (HOL4.FromLem.Family.sentence V '' ps) (HOL4.FromLem.Family.sentence V q) :=
  Comorphism.entails_iff (toHOL4 V) (hol4_expansive V) S ps q

theorem isabelle_entails :
    (plain.room S).Entails ps q ↔
      (isabelle.I.obj S).Entails (ToIsabelle.translate '' ps) (ToIsabelle.translate q) :=
  Comorphism.entails_iff toIsabelle isabelle_expansive S ps q

end Silmaril.Logic.Lem.Development
