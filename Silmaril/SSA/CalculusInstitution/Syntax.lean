module

public import Silmaril.SSA.CalculusInstitution.Signature
public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms

/-! # Equation languages over Neel Krishnaswami's intrinsically typed syntax -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open _root_.SSA

/-- Computations with a common effect, context and result type. -/
abbrev direct (ε : Eff) : Language Sig where
  Judgment S := Ctx S × S.Ty
  Term {S} j := Tm S ε j.1 j.2

/-- Includes both label terms and regions. -/
abbrev labels : Language Sig where
  Judgment S := Ctx S × S.LTy × S.CTy
  Term {S} j := LTm S j.1 j.2.1 j.2.2

/-- EEC† values, including linear functions. -/
abbrev Enriched.values : Language Sig where
  Judgment S := EEC.Ctx S × EEC.VTy S.Base
  Term {S} j := EEC.Val S j.1 j.2

/-- EEC† computations with their value context, stoup and result type. -/
abbrev Enriched.computations : Language Sig where
  Judgment S := EEC.Ctx S × EEC.Stoup S × EEC.CTy S.Base
  Term {S} j := EEC.Cmp S j.1 j.2.1 j.2.2

end Silmaril.SSA.CalculusInstitution
