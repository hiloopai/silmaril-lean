module

public import Silmaril.SSA.KrishnaswamiDetRuns.RA.SafetyInstOrder.Thms
public import Silmaril.SSA.RAStandardOrder.Judgment.Thms

/-! Native judgments for Neel Krishnaswami's inductive run effects. -/

@[expose] public section

namespace SSA.RAInductiveOrder

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg RunEffects.Judgment
open scoped ProdAlg

variable {A Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A Mem]
  (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop}
  {j : CJudg (thr A) (eff A)}

/-- Native safety, inductive SC run effects and the standard SC pool equality
at both flags. At equations native endpoint safety is a separate property. -/
abbrev Native (j : CJudg (thr A) (eff A)) : Prop :=
  V4b3f8f5b.Ref.CJudg.SemInOrder (Specified.Ref.raSafety R specs_valid) (fun _ => poolEqRuns A) j

/-- Require first-segment restoration at the combined input of an invariant
step. Such a step always concludes a region typing. -/
def RestoresInput : CJudg (thr A) (eff A) → Prop
  | .reg _ _ r P _ => Restores r P
  | _ => False

end SSA.RAInductiveOrder
